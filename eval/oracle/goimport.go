package main

import "strconv"

func goImport(file string) ([]Fact, error) {
	f, err := parseGo(file)
	if err != nil {
		return nil, err
	}
	var facts []Fact
	for _, spec := range f.Imports {
		path, err := strconv.Unquote(spec.Path.Value)
		if err != nil {
			return nil, err
		}
		facts = append(facts, Fact{Requires, path})
	}
	return facts, nil
}
