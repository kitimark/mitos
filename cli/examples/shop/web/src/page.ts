import type { Transport } from "@connectrpc/connect";
import { ordersClient } from "./client";

export class OrderPage {
  constructor(private readonly transport: Transport) {}

  async open(id: string): Promise<string> {
    const order = await ordersClient(this.transport).get({ id });
    return this.heading(order.title);
  }

  close = async (id: string) => {
    const { cancel } = ordersClient(this.transport);
    await cancel({ id });
  };

  private heading(title: string) {
    return `Order: ${title}`;
  }
}
