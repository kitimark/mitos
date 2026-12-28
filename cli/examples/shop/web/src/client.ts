import type { DescService } from "@bufbuild/protobuf";
import { createClient, type Transport } from "@connectrpc/connect";
import { Orders } from "../gen/orders/v1/orders_pb";

/** A client is made in one place, so no page names the library. */
const clientFor =
  <S extends DescService>(service: S) =>
  (transport: Transport) =>
    createClient(service, transport);

export const ordersClient = clientFor(Orders);
