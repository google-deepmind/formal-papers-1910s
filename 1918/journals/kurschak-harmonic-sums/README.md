# Kürschák on consecutive harmonic sums

Source version: the Hungarian article in volume 27 (1918), pp. 299–300;
see [formalization.yaml](formalization.yaml) and the [original scan](https://real-j.mtak.hu/7278/1/MTA_MatematikaiEsPhysikaiLapok_27.pdf#page=304).

## Source & Attribution

József Kürschák, *A harmonikus sorról*, **Mathematikai és Physikai Lapok**
27 (1918), 299–300. The [Academy's volume record](https://real-j.mtak.hu/7278/)
provides the scan; PDF pages 304–305 correspond to the printed pages.
This is a pre-1931 publication, and the
[Hungarian Academy's biographical record](https://akademikus.mtak.hu/adatlap/kurschak-jozsef/)
gives 1933 as Kürschák's year of death. The original article is public domain;
no scan, transcription, or translation is included. The Lean code and
documentation are contributed under Apache-2.0.

## Paper-to-Lean map

The sole source file is [Main.lean](Papers/kurschak_harmonic_sums/Main.lean).
All declarations are in namespace `Papers.kurschak_harmonic_sums`.

| Printed source | Lean declaration | Content |
| --- | --- | --- |
| §1, p. 299, proof | `exists_between_of_equal_order` | Two positive numbers with the same dyadic order have a number of strictly greater order strictly between them. |
| §1, p. 299, lemma | `exists_peak` | The largest dyadic order in a nonempty consecutive interval occurs at exactly one point. |
| §2, p. 300, denominator argument | `valuation_at_peak`, `reduced_orders_at_peak` | The valuation of the sum is the negative of the peak order. In lowest terms the numerator is odd, and the denominator has exactly that order. |
| §2, pp. 299–300, theorem | `harmonic_tail_not_integer` | For positive n and k, the sum of reciprocals from n+1 through n+k is not an integer. |

## Formalization Notes

The interval is indexed by predecessors: an index i in the half-open
interval [n,n+k) denotes the denominator i+1. This avoids zero
denominators and gives exactly the difference `harmonic (n + k) - harmonic n`.
The proof uses the valuation on rationals, not a completion.
The input sum is nonzero because all its terms are positive.

The paper states its result for positive natural numbers. We also record
the precise boundary under Lean's natural-number convention: `integral_iff`
says integrality occurs exactly when k=0 (the empty sum) or n=0 and k=1
(the single term 1). For k≥2 the result includes n=0
(`harmonic_interval_not_integer`). Mathlib's `harmonic_not_int` addresses
prefixes only; an interval with n>0 is not a direct consequence of
subtracting two nonintegers. For example, n=2 and k=3 give 47/60, whose
denominator has dyadic order two, the order of the peak denominator 4.

The formalization was prepared with OpenAI GPT-6.2 Astra (Ultra).
