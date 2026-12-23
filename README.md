# Exact divisor counts in several intervals

[Formal statements](Statements.md) · [Mathematical argument and examples](Proof.md) · [Full proof in Lean](JointProfiles.lean)

For a single interval $(y,2y]$, the ratio $x/y^2$ changes which divisor counts are common near $x$. When this ratio tends to 2, the map $d\mapsto n/d$ almost preserves the interval for $n$ near $x$. Odd counts then become negligible on the scale of integers with a hit. When the ratio tends to 3, every fixed positive count has the full order of magnitude.

## Classification

Take finitely many fixed intervals $(a_j,b_j]$ with $0<a_j<b_j$. They may overlap. Let $v(z)$ be their vector of indicators. For each integer $x-h<n\le x$ record the vector

$$
V(n)=\sum_{d\mid n}v(d/y).
$$

Suppose $y\to\infty$, $x\ge y^2$, $x/(\log y)^{10}\le h=o(x)$ and $x/y^2\to T\in[1,\infty]$.

For finite $T$, form all finite sums of vectors $v(z)+v(T/z)$ for $z>0$, excluding endpoints for both arguments. For infinite $T$ use $v(z)$ alone away from endpoints. Include the empty sum.

For each fixed nonzero count vector, [Window.Joint.point_four](JointProfiles.lean#L25300) gives the following dichotomy.

* If the vector is such a sum, the number of integers with that profile is of order $hD(y)$.
* All integers whose vectors cannot be so formed, taken together, have count $o(hD(y))$.

Here $D(y)=(\log y)^{-\delta}(\log\log y)^{-3/2}$ with $\delta=1-(1+\log\log 2)/\log 2$. For a nonempty family [Window.Joint.total](JointProfiles.lean#L25244) gives order $hD(y)$ for the number of integers with a hit.

The [written argument](Proof.md) also discusses applications to rectangular tables. Those applications are outside the formalized statement.

## Verify the proof

Install Git and [elan](https://github.com/leanprover/elan). Run the following in a shell on Linux, macOS or WSL.

```sh
git clone https://github.com/alexdv124/joint-divisor-profiles.git
cd joint-divisor-profiles
sh verify.sh
```

The script uses the pinned [Lean toolchain](lean-toolchain) and [mathlib revision](lakefile.toml). It fetches the required cache, checks each proof with warnings treated as errors and replays its declarations in a fresh Lean process. The last step uses the same Lean kernel. The main axiom report must list only `propext`, `Classical.choice` and `Quot.sound`.

Recorded checks for the standalone sources include their SHA-256 digests. [joint-check.txt](joint-check.txt).

The [GitHub Actions workflow](.github/workflows/verify.yml) can also be launched manually from the Actions tab.

## Review

This project grew out of AI-assisted mathematical research using OpenAI Codex. The precise Lean declarations determine the scope of the result. Independent checks of the statements and references to prior work are welcome.
