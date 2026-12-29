// The names of @protobuf-ts/runtime-rpc 2.11.1 that generated code and a client use, and nothing else of it.
interface IMessageType<T extends object> { create(value?: object): T }
export interface ServiceInfo { readonly typeName: string; readonly methods: MethodInfo[]; readonly options?: object }
export interface MethodInfo<I extends object = any, O extends object = any> { readonly service: ServiceInfo; readonly name: string; readonly localName?: string; readonly serverStreaming?: boolean; readonly clientStreaming?: boolean; readonly I: IMessageType<I>; readonly O: IMessageType<O> }
export declare class ServiceType implements ServiceInfo {
  readonly typeName: string;
  readonly methods: MethodInfo[];
  readonly options: object;
  constructor(typeName: string, methods: { name: string; localName?: string; I: any; O: any; [key: string]: any }[], options?: object);
}
export interface RpcOptions { interceptors?: RpcInterceptor[] }
export declare class UnaryCall<I extends object = object, O extends object = object> { readonly request: I; readonly response: Promise<O> }
export declare class ServerStreamingCall<I extends object = object, O extends object = object> { readonly request: I; readonly responses: AsyncIterable<O> }
export declare class ClientStreamingCall<I extends object = object, O extends object = object> { readonly requests: { send(message: I): Promise<void> }; readonly response: Promise<O> }
export declare class DuplexStreamingCall<I extends object = object, O extends object = object> { readonly requests: { send(message: I): Promise<void> }; readonly responses: AsyncIterable<O> }
export interface RpcTransport {
  mergeOptions(options?: Partial<RpcOptions>): RpcOptions;
  unary<I extends object, O extends object>(method: MethodInfo<I, O>, input: I, options: RpcOptions): UnaryCall<I, O>;
  duplex<I extends object, O extends object>(method: MethodInfo<I, O>, options: RpcOptions): DuplexStreamingCall<I, O>;
}
export type NextUnaryFn = (method: MethodInfo, input: object, options: RpcOptions) => UnaryCall;
export interface RpcInterceptor { interceptUnary?(next: NextUnaryFn, method: MethodInfo, input: object, options: RpcOptions): UnaryCall }
export declare function stackIntercept<I extends object, O extends object>(kind: "unary", transport: RpcTransport, method: MethodInfo<I, O>, options: RpcOptions, input: I): UnaryCall<I, O>;
export declare function stackIntercept<I extends object, O extends object>(kind: "serverStreaming", transport: RpcTransport, method: MethodInfo<I, O>, options: RpcOptions, input: I): ServerStreamingCall<I, O>;
export declare function stackIntercept<I extends object, O extends object>(kind: "clientStreaming", transport: RpcTransport, method: MethodInfo<I, O>, options: RpcOptions): ClientStreamingCall<I, O>;
export declare function stackIntercept<I extends object, O extends object>(kind: "duplex", transport: RpcTransport, method: MethodInfo<I, O>, options: RpcOptions): DuplexStreamingCall<I, O>;
