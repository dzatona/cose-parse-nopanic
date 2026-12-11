# EXTRACT — modelling notes

`rust/src/lib.rs` is a single-file `no_std` crate (`#![forbid(unsafe_code)]`)
containing a canonical-CBOR reader, the `COSE_Sign1` envelope and
protected-header decoders, a `Sig_structure` builder, and a looping
array-of-uints walk. It is written so that Charon and Aeneas can extract it
without opaque axioms for unknown core functions.

## What is in the crate

| Item | Role |
|---|---|
| `Reader` (`take`, `read_head`, `read_uint`, `read_bstr`, `read_bstr_fixed_64`, `read_bstr_fixed_16`, `read_array_header`, `read_map_header`, `read_fixed_byte`, `next_map_key`, `finish`) | canonical CBOR decoding, rejecting non-canonical and indefinite-length forms |
| `read_sign1_envelope` | array of 4, protected bstr, empty unprotected map, payload bstr, 64-byte signature bstr, end of input |
| `decode_protected_header` | unrolled map `{1: -8, 4: kid (16 bytes), 100: typ}` |
| `build_sig_structure` | RFC 9052 `Sig_structure` into an owned `[u8; 4096]` buffer |
| `parse_sign1` | the three steps above, then `Parsed`; no signature check |
| `slice_validated_uints` | array of uints with `while seen < count` (the looping case) |

Public free functions taking `&[u8]` (`read_uint`, `read_bstr`, ...) exist so
that each theorem is a statement about arbitrary input bytes.

## Not modelled

Signature verification, public keys, payload decoding, the application meaning
of `Typ`, unions, `MaybeUninit`, raw pointer casts, a CBOR encoder
(tests hand-write their vectors), and full RFC 8949 / 9052 / 9053.

## Constructs rewritten for Aeneas

A direct translation produced `axiom`s for unknown core functions, which would
become extra axioms under the theorem. The crate therefore uses bounds-checked
forms with the same observable behaviour:

| Idiomatic form | Form used | Why |
|---|---|---|
| `x.ok_or(E)?` | `match x { Some(v) => v, None => return Err(E) }` | avoids the `ok_or` axiom |
| `take(1)?.first().copied().ok_or(..)` | `get_u8(take(1)?, 0)?` | avoids `first` / `copied` / `ok_or` |
| `bytes.try_into().map_err(..)` for `[u8; 2/4/8]` | `get_u8(bytes, i)?` into `from_be_bytes([...])` | avoids `try_into` / `map_err` |
| `u8::try_from(v).is_ok()` (also u16, u32) | `v <= u64::from(u8::MAX)` | avoids the integer `TryFrom` axiom; same bound |
| `u64::try_from(len)` | `len as u64` | `usize` fits in `u64` on supported targets |
| `if let Some(l) = *last && key <= l` | nested `if let` | Aeneas does not model let-chains |
| `dest.copy_from_slice(bytes)` | equal-length check, then copy | the panic path becomes `Err(BufferTooSmall)` |
| `out.get(..n).ok_or(BufferTooSmall)` | `if n > MAX_MESSAGE_LEN` | no re-slicing of the owned array |
| `?` / `return` inside `while` | error captured in a local; loop exits when set | Aeneas rejects early returns in loops |
| `&mut [u8]` sink and generic `impl Sink` | concrete `SliceSink` owning `[u8; 4096]` | avoids `FnOnce` + `&mut [u8; N]` |
| `#[derive(Debug, Clone, Copy)]` on `Reader`, `Envelope`, `Parsed` | omitted (`Debug` only under `cfg(test)` on enums) | avoids an unused slice `fmt` axiom |
| `thiserror` error enums | plain `Copy` enums with a manual `From<CodecError>` | no proc-macro dependency for Charon |

Fixed-length bstr readers check the length only after `take`, so a truncated
64-byte (or 16-byte) claim stays `UnexpectedEnd`, not `WrongLength`.

Two guards introduced by the rewrites are unreachable in the Aeneas model and
are discharged in `lean/NoPanic.lean`: `write_bytes_dest_len_eq`
(`dest.len = bytes.len` after `get_mut(len..len+n)` returns `Some`) and
`sig_structure_len_le_max` (`SliceSink.len ≤ MAX_MESSAGE_LEN` is an invariant
of `new` and `write_bytes`, so the `written_len > MAX` branch is not taken).

## Regenerating

See [`PROOF.md`](PROOF.md) (Reproduce) and [`TOOLCHAIN.md`](TOOLCHAIN.md).
