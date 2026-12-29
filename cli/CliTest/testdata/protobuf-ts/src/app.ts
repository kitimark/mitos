import { GrpcTransport } from "@protobuf-ts/grpc-transport";
import type { DuplexStreamingCall, UnaryCall } from "@protobuf-ts/runtime-rpc";
import { type IKeysClient, KeysClient } from "../gen/keys/keys.client";
import * as first from "../gen/first/keys";
import * as made from "../gen/made/keys.client";

const transport = new GrpcTransport({ host: "localhost" });

// By the class and by its interface.
export function byClass() { return new KeysClient(transport).getAPIKey({}); }
export function byInterface(c: IKeysClient) { return c.listAllKeys({}); }
export function upload(c: IKeysClient) { return c.upload2Part(); }
export function renamed(c: IKeysClient) { return [c.toString$({}), c.methods$({})]; }
export function byVersionOne(c: first.IKeysClient) { return c.delete({}); }
export function byDeclaration(c: made.KeysClient) { return c.getAPIKey({}); }

// By a type that is made from the interface, as for a client that crosses a border between processes.
type Thin<T> = T extends UnaryCall<infer I, infer O> ? (input: I) => Promise<O> : T extends DuplexStreamingCall<infer I, infer O> ? () => [I, O] : never;
export type ThinClient<C> = { [M in keyof C]: C[M] extends (...args: infer _) => infer R ? Thin<R> : never };
export type Keys = ThinClient<IKeysClient>;
export class Page {
  constructor(private readonly keys: Keys) {}
  async open() { return this.keys.getAPIKey({}); }
  sync() { return this.keys.sync(); }
}
export function taken({ delete: drop }: Keys) { return drop({}); }
export function later(c: IKeysClient) { return () => c.sync(); }

// A double sends nothing, and who sets one sends nothing.
export class Double implements Partial<Keys> { getAPIKey = async () => ({}); }
export function setsDouble(k: Keys) { k.getAPIKey = async () => ({}); }
