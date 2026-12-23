package main

import "strconv"

func goImport(file string) ([]Observation, error) {
	f, err := parseGo(file)
	if err != nil {
		return nil, err
	}
	var observations []Observation
	for _, spec := range f.Imports {
		path, err := strconv.Unquote(spec.Path.Value)
		if err != nil {
			return nil, err
		}
		var fields []Field
		if spec.Name != nil {
			fields = append(fields, Field{"alias", spec.Name.Name})
		}
		fields = append(fields, Field{"package", path})
		observations = append(observations, Observation{"go.import", fields})
	}
	return observations, nil
}
