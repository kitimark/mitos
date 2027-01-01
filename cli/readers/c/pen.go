package main

import (
	"bufio"
	"encoding/binary"
	"errors"
	"io"
)

// How a value is written: numbers with seven bits in a byte, and each text once. Cli/Codec.lean has the same, with the proof that it reads back.
type pen struct {
	out   []byte
	texts []string
	ids   map[string]int
}

func (p *pen) nat(n int) { p.out = binary.AppendUvarint(p.out, uint64(n)) }
func (p *pen) bool(b bool) {
	if b {
		p.out = append(p.out, 1)
	} else {
		p.out = append(p.out, 0)
	}
}
func (p *pen) text(s string) {
	i, ok := p.ids[s]
	if !ok {
		i = len(p.texts)
		p.ids[s] = i
		p.texts = append(p.texts, s)
	}
	p.nat(i)
}

func encode(x Say) []byte {
	p := &pen{ids: map[string]int{}}
	p.Say(x)
	return p.done()
}

// encodeUnits writes the answer to `read` one unit after the other. All of them together would need several times the memory of their bytes.
func encodeUnits(names []string, unit func(string) *Unit) []byte {
	p := &pen{ids: map[string]int{}}
	p.Say(Say{IsSay: SayRead})
	p.out = p.out[:len(p.out)-1] // the length of the empty list
	p.nat(len(names))
	for _, n := range names {
		p.Unit(*unit(n))
	}
	return p.done()
}

func (p *pen) done() []byte {
	head := binary.AppendUvarint(nil, uint64(len(p.texts)))
	for _, t := range p.texts {
		head = append(binary.AppendUvarint(head, uint64(len(t))), t...)
	}
	return append(head, p.out...)
}

type eye struct {
	b     []byte
	texts []string
	err   error
}

func (r *eye) nat() int {
	n, k := binary.Uvarint(r.b)
	if k <= 0 {
		r.err, r.b = errors.New("cut"), nil
		return 0
	}
	r.b = r.b[k:]
	return int(n)
}
func (r *eye) text() string {
	if i := r.nat(); i < len(r.texts) {
		return r.texts[i]
	}
	r.err = errors.New("no such text")
	return ""
}
func (r *eye) bool() bool { return r.which(2) == 1 }

// which of n cases: a 1 for each that it is not
func (r *eye) which(n int) int {
	i := 0
	for i < n-1 && len(r.b) > 0 {
		b := r.b[0]
		r.b = r.b[1:]
		if b == 0 {
			break
		}
		i++
	}
	return i
}

func decode(b []byte) (Ask, error) {
	r := &eye{b: b}
	for n := r.nat(); n > 0 && r.err == nil; n-- {
		k := r.nat()
		if k > len(r.b) {
			return Ask{}, errors.New("cut")
		}
		r.texts, r.b = append(r.texts, string(r.b[:k])), r.b[k:]
	}
	x := r.Ask()
	return x, r.err
}

func receive(in *bufio.Reader) (Ask, error) {
	n, err := binary.ReadUvarint(in)
	if err != nil {
		return Ask{}, err
	}
	b := make([]byte, n)
	if _, err := io.ReadFull(in, b); err != nil {
		return Ask{}, err
	}
	return decode(b)
}
