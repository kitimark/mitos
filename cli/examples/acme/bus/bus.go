// Package bus is a private library. Nothing outside this company knows it.
package bus

type Handler func(body string)

type Client struct{ handlers map[string]Handler }

func (c *Client) Publish(topic, body string)          { c.handlers[topic](body) }
func (c *Client) Subscribe(topic string, h Handler)    { c.handlers[topic] = h }
