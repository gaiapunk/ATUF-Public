# PC-677: Sharp depth-two dissipation for a switching Brownian circle

For the exact two-sheet Brownian timing inverse, both sheets must be
occupied: the stationary mass on each sheet is strictly positive. Under
this hypothesis, the sharp microscopic entropy rate is \(v^2/D_0\) when
every physical gap has positive integrated total switching. A separate
spectral separation condition permits inactive gaps. Both results retain
the joint absolute timing intensity and the declared physical reversal.

- [Proof](proof.md) and [independent review](independent-review.md)
- [Sources and prior results](sources.md)
- [Lean statements, archived output, and pinned replay instructions](verification.md)
- [Release preparation and verification log](log.md)
- [MIT license](LICENSE) and [third-party notices](THIRD-PARTY-NOTICES.md)

Run `shasum -a 256 -c SHA256SUMS` and `python3 lean/replay.py --check-sources`
from this directory to verify the release files and the 458-module dependency
order.
