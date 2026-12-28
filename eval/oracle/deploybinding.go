package main

import (
	_ "embed"
	"encoding/json"
	"errors"
)

//go:embed deploybinding.lean
var deployBindingSource string

func deployBinding(files []string) ([]reading, error) {
	return leanReadings("deploybinding.lean", deployBindingSource, files, func(line []byte) ([]Observation, error) {
		var answer struct {
			Observations []struct {
				Type   string
				Fields [][2]string
			}
		}
		if err := json.Unmarshal(line, &answer); err != nil {
			return nil, err
		}
		if answer.Observations == nil {
			return nil, errors.New("neither observations nor refused")
		}
		var observations []Observation
		for _, o := range answer.Observations {
			var fields []Field
			for _, f := range o.Fields {
				fields = append(fields, Field{f[0], f[1]})
			}
			observations = append(observations, Observation{o.Type, fields})
		}
		return observations, nil
	})
}
