# gralha-uint64

Use two U32 words to represent an unsigned 64-bit file size or offset.

```bend
import gralha-uint64@0.1.0.0/u64.bend as U64
```

The high word comes first. See `LAWS.bend` for the arithmetic properties
and `PROOF.bend` for the proofs.
