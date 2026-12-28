// Package store keeps the orders.
package store

var titles = map[string]string{"1": "Tea"}

func Find(id string) string { return titles[id] }

func Remove(id string) { delete(titles, id) }
