# P1 — Discrete Grönwall inequality

This phase develops a machine-checked discrete recurrence estimate and introduces induction, finite sums, ordered arithmetic, and theorem composition in Lean 4.

## Mathematics

Let $u:\mathbb N\to\mathbb R$, $\lambda,c\ge0$, and assume $u_{n+1}\le(1+\lambda)u_n+c$ for every natural number $n$. Write $q=1+\lambda$ and $S_n=\sum_{k=0}^{n-1}q^k$. Then

$$u_n\le q^nu_0+cS_n.$$

When $\lambda=0$, the bound becomes $u_n\le u_0+cn$. When $\lambda>0$, using $\lambda S_n=q^n-1$ and $c\ge0$ yields

$$u_n\le q^n(u_0+c/\lambda).$$

The last bound is weaker than the exact finite-sum form but is convenient in applications. The proof of the finite-sum estimate requires only nonnegativity of $q$, not of $c$.

## Proof outline

1. Induct on $n$; the base case uses the empty sum and the zeroth power.
2. Apply the recurrence, then multiply the induction hypothesis by the nonnegative coefficient and add $c$.
3. Use $S_{n+1}=qS_n+1$ and the successor-power identity to close the calculation.
4. Handle the zero parameter separately, and use the geometric sum identity for the positive-parameter closed form.

## Deliverables and verification

| File | Results |
| --- | --- |
| [DiscreteGronwall.lean](DiscreteGronwall.lean) | 109 lines; two private auxiliary lemmas and four public theorems |
| [Practice.lean](Practice.lean) | 201 lines; eight completed exercises, a general recurrence extension, and API queries/audit commands |

The library's public theorems are `finite_sum_bound`, `finite_sum_bound_zero`, `closed_form_of_finite_sum_bound`, and `discrete_gronwall_closed_form`. The formal module was built and independently consumed on 2026-12-05; the local research workspace retains the original integration evidence.

On 2026-12-08, `lake env lean P1/Practice.lean` completed with exit code 0 in 15.32 seconds, without errors or warnings. The four corresponding practice theorems and `P1Practice.finite_sum_bound_general` depend only on `propext`, `Classical.choice`, and `Quot.sound`. The latter audit was also run by temporarily appending a command through standard input, without changing the source. The exercise instructions mentioning placeholders are historical comments, not unfinished proofs.

Original audited source SHA-256 values:

- `DiscreteGronwall.lean`: `31BD1BEE9F100E193533853FA02A1F62BB301D095B1EAB2A28007EB48AED5822`
- `Practice.lean`: `3139777BA04E9051D81DAFB810E1886E67E7BD36D63FFB7471CF5F1555D8A9B5`

To check the generalization interactively, use `#print axioms P1Practice.finite_sum_bound_general` at the end of the practice file (outside its namespace).

## Learning reflection — 2026-12-08

The practice covers InfoView, induction, local facts, calculation chains, rewriting and simplification, congruence, associative-commutative normalization, anonymous functions, logical equivalence, and theorem composition. It is separate from the AI-assisted formal library and does not import that library.

The generalization replaces $1+\lambda$ with an arbitrary nonnegative $q$ and removes the unnecessary condition $c\ge0$. The learner constructed the induction and main inequality chain, then received targeted assistance on choosing the geometric-sum rewrite and distinguishing simplification rules from proof terms. The final steps reuse `geom_sum_succ`, `pow_succ'`, `simp only [mul_add, mul_one]`, and `ac_rfl`.

This is evidence of early independent formalization with limited assistance, not fully unaided mastery. Future work will strengthen Mathlib search, lemma selection, algebraic normalization, and debugging in new mathematical contexts. The next research topic remains subject to separate confirmation; the present release does not claim a novel mathematical theorem.
