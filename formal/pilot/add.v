// SPDX-License-Identifier: Apache-2.0
// An independently synthesized candidate for the bit slice in Slice.v.
// Input/output order at the checker boundary is explicit.
module slice(input a, b, cin, output sum, cout);
    wire prop = a ^ b;
    assign sum = prop ^ cin;
    assign cout = (a & b) | (prop & cin);
endmodule
