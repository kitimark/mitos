// The names of @protobuf-ts/runtime 2.11.1 that generated code uses, and nothing else of it.
export interface BinaryReadOptions { readUnknownField: boolean | "throw" | ((typeName: string, message: any, fieldNo: number, wireType: number, data: Uint8Array) => void) }
export interface BinaryWriteOptions { writeUnknownFields: boolean | ((typeName: string, message: any, writer: IBinaryWriter) => void) }
export interface IBinaryReader { len: number; pos: number; tag(): [number, number]; skip(type: number): Uint8Array }
export interface IBinaryWriter { uint32(value: number): IBinaryWriter }
export type PartialMessage<T extends object> = { [K in keyof T]?: T[K] };
export declare class MessageType<T extends object> {
  constructor(name: string, fields: readonly unknown[]);
  readonly typeName: string;
  readonly messagePrototype: object;
  create(value?: PartialMessage<T>): T;
}
export declare class UnknownFieldHandler { static onRead(typeName: string, message: any, fieldNo: number, wireType: number, data: Uint8Array): void; static onWrite(typeName: string, message: any, writer: IBinaryWriter): void }
export declare function reflectionMergePartial<T extends object>(info: MessageType<T>, target: T, source: PartialMessage<T>): void;
