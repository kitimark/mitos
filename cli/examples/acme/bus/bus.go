// Package bus is a private library. Nothing outside this company knows it.
package bus

import (
	"bufio"
	"net"
	"strings"
)

type Handler func(body string)

type Client struct {
	conn     net.Conn
	handlers map[string]Handler
}

func (c *Client) Publish(topic, body string)        { c.conn.Write([]byte(topic + " " + body + "\n")) }
func (c *Client) Subscribe(topic string, h Handler) { c.handlers[topic] = h }

// Listen runs the handlers for what comes from the other side.
func (c *Client) Listen() {
	for lines := bufio.NewScanner(c.conn); lines.Scan(); {
		topic, body, _ := strings.Cut(lines.Text(), " ")
		c.handlers[topic](body)
	}
}
