# Schur’s theorem and the Fermat congruence

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

Issai Schur, *Über die Kongruenz xᵐ + yᵐ ≡ zᵐ (mod. p).*
[Jahresbericht der Deutschen Mathematiker-Vereinigung, vol. 25](https://resolver.sub.uni-goettingen.de/purl?PPN37721857X_0025),
pp. 114–117. We use 1916, as in the reference list of
[Erdős and Rado, *A Combinatorial Theorem* (1950), p. 255](https://www.renyi.hu/~p_erdos/1950-01.pdf#page=7). The
[bound volume title page](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN37721857X_0025/LOG_0003.pdf)
bears the date 1917. The original article is in the public domain: even the
later date predates 1931 (United States), and [Schur died in 1941](https://mathshistory.st-andrews.ac.uk/Biographies/Schur/)
([German copyright term](https://www.gesetze-im-internet.de/urhg/__64.html)).
No scans are distributed. The Lean code and documentation are licensed under
Apache-2.0.

The Göttingen scan splits the article. Read
[pp. 114–116](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN37721857X_0025/LOG_0014.pdf)
and then [p. 117](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN37721857X_0025/LOG_0015.pdf)
(the top of the first printed page and the footnote at the bottom, not the
following article by Mehmke).

## Results and source map

Write Nₘ for the **last** length admitting a partition into m sum-free rows.
For m > 0, the article gives (3ᵐ − 1)/2 ≤ Nₘ < m! exp(1) and applies the upper
bound to power residues modulo a prime. All local names below belong to
`Papers.schur_fermat_congruence` in
[`Main.lean`](Papers/schur_fermat_congruence/Main.lean).

| Original | Declaration and scope |
| --- | --- |
| p. 114, Hilfssatz | `schur_difference`: among 1,…,N with N > m! exp(1), two entries in one row have their positive difference in that row. |
| pp. 114–115, (1) | `fermat_congruence_int`: for every positive integer m and every prime p > m! exp(1) + 1, there are integers x, y, z each coprime to p with xᵐ + yᵐ ≡ zᵐ (mod p). `fermat_congruence` gives natural representatives. |
| p. 115, general exponents | `gcd_power` turns a d-th power of a unit into an m-th power, d = gcd(m,p−1). `fermat_congruence_of_partition` only needs N_d < p−1. |
| pp. 115–116, (2)–(5) | `schurPartitionNumber_lt_schurBound`, `schurPartitionNumber_bounds`: a scheme has length strictly less than the finite forcing bound, which is ⌊m! exp(1)⌋. |
| p. 116, maximum | `exists_sumFree_iff`, `all_rows_used`: a word of length N is feasible exactly when N ≤ Nₘ; every row of a maximal word is occupied. |
| pp. 116–117, construction | `SumFree.tripleRows`, `example_schemes`, `example_entries`: the specified lift from length N to 3N + 1 and the printed schemes of lengths 4 and 13. |
| p. 117, lower bound | `schurPartitionNumber_bounds` gives (3ᵐ − 1)/2 ≤ Nₘ. PaperLib already provides the recurrence Nₘ₊₁ ≥ 3Nₘ + 1. |
| p. 117, comparison | `dicksonBound_lt_geometric`, `dickson_comparison`: the geometric lower bound exceeds the cited polynomial for m ≥ 7, and exceeds C times it for natural C and m ≥ max(7, 2C + 5). |
| p. 117, footnote 1 | `schurPartitionNumber_eq_iff`: for positive m, equality with (3ᵐ − 1)/2 holds exactly when m ≤ 3. |

## Formalization Notes

- A row word assigns a colour to every natural number, but uses only entries
  1,…,N. The two summands can be equal: a row may not contain both x and 2x.
  When m > 0, any finite word extends outside the interval. Empty rows are
  allowed; a maximal word cannot have one, since that row could take N + 1.
- The residue rows classify discrete logarithms by their remainder modulo d.
  The unit group has order p−1; Bézout's identity supplies the power conversion.
  A monochromatic sum cancels one common power of a generator. This proof
  uses choice, assumes neither that m is prime nor that m divides p−1, and
  makes no optimality claim for the sufficient threshold N_d < p−1.
  Coprimality is with p, not pairwise. The assertion is a congruence, not an
  equality of integer powers.
- For the footnote, `extendRows_of_sumFree` proves that any valid three-colour
  word of length 14 would pass the prefix search, whose value the kernel
  reduces to false. The printed example attains 13. PaperLib gives N₄ ≥ 42,
  already strictly greater than 40; the recurrence propagates strictness.
  The exact fourth value is not needed.
- Schur quotes an earlier prime-exponent bound of Dickson. We prove the
  comparison with that polynomial, without assuming or reproving the cited
  congruence estimate. We formalize the conclusions, not each intermediate
  rearrangement of the original proof.

## Relation to PaperLib and other formalizations

The partition convention already exists:
[SchurTemplate](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/ExtremalGraphTheory/SchurTemplate.lean#L186-L211)
provides `Nat.schurPartitionNumber m` and the exact identity
`Nat.schurNumber m = Nat.schurPartitionNumber m + 1`. The latter left-hand side
is the first forcing length in
[SchurNumbers](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/ExtremalGraphTheory/SchurNumbers.lean#L160-L174).
The word bridge uses these declarations, including the zero-length case.
We also reuse the first two positive values, geometric lower bound, recurrence
and width-ten template. The article's explicit lift sends 3x and 3x−1 to the
old row of x and 3x+1 to the new row; the numeric recurrence alone would not
verify the printed word.

The finite obstruction in
[SumFree](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Additive/SumFree.lean#L836-L842)
and the exact floor formula in
[SchurFolkmanRado](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Ramsey/RadoColumns/SchurFolkmanRado.lean#L69-L111)
use separate but equal recurrences. We identify them by induction and apply
both results, rather than proving these bounds again.

The [2025 package on monochromatic products](https://github.com/google-deepmind/formal-papers-2025/tree/c35046c6f54f42487dcdc813a46d326f771723eb/arxiv/2512.04916) also reports the
three-colour forcing length 14. Papers are standalone packages; the finite
check here is local to the footnote, not a claim of a new numerical result.
