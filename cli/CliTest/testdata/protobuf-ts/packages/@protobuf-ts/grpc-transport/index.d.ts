// The one name of @protobuf-ts/grpc-transport 2.11.1 that a client uses.
import type { DuplexStreamingCall, MethodInfo, RpcOptions, RpcTransport, UnaryCall } from "@protobuf-ts/runtime-rpc";
export declare class GrpcTransport implements RpcTransport {
  constructor(options: { host: string });
  mergeOptions(options?: Partial<RpcOptions>): RpcOptions;
  unary<I extends object, O extends object>(method: MethodInfo<I, O>, input: I, options: RpcOptions): UnaryCall<I, O>;
  duplex<I extends object, O extends object>(method: MethodInfo<I, O>, options: RpcOptions): DuplexStreamingCall<I, O>;
}
