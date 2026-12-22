module

public import PaperLib.SetTheory.Cardinal.PseudoPower

import PaperLib.SetTheory.Pcf.ShelahCoveringDischarge

/-!
# Shelah's PCF Covering Theorem under $\mathrm{SSH}$ and ZFC Sharpness Witnesses

This module proves Shelah's countable-cofinality PCF covering bound for the countable-subset poset
`PaperLib.Order.CountableSubsetPoset` under Shelah's Strong Hypothesis
(`Cardinal.ShelahStrongHypothesis`) entirely under standard Lean axioms, derives the full dichotomy
for all uncountable cardinals $\tau > \aleph_0$ by transfinite induction together with the exact
evaluation of `Order.cof (ℕ → Finset τ.ord.ToType)` under $\mathrm{SSH}$ and $\mathrm{GCH}$, and
establishes unconditional ZFC base cases and sharpness witnesses:

1. **Unconditional ZFC base cases and sharpness witnesses**:
   - Base cases at $\aleph_0$ and $\aleph_1$:
     `Cardinal.cof_fun_nat_finset_aleph0`,
     `Cardinal.cof_countableSubsetPoset_aleph_one_and_fun_nat_finset`,
     `Cardinal.cof_fun_nat_finset_aleph_one`.
   - Unconditional finite-index successor aleph evaluation ($\tau = \aleph_{n+1}$ for all
     $n \in \mathbb{N}$): `Cardinal.cof_countableSubsetPoset_aleph_nat_succ`.
   - Hypothesis-sharpness at $\tau = \aleph_0$ (showing $\aleph_0 < \tau$ cannot be omitted from
     the $\tau^+$ formula): `Cardinal.cof_countableSubsetPoset_aleph0_ne_succ`.
   - Diagonalization sharpness at $\tau = \aleph_\omega$ ($\mathrm{cf}(\aleph_\omega) = \aleph_0$,
     showing $\aleph_0 < \mathrm{cf}(\tau)$ cannot be omitted from the $\tau$ formula):
     `Cardinal.aleph_omega0_lt_cof_countableSubsetPoset`,
     `Cardinal.succ_aleph_omega0_le_cof_countableSubsetPoset`, and
     `Cardinal.succ_aleph_omega0_le_cof_fun_nat_finset`.
2. **Shelah's PCF covering bound at countable cofinality (proved under standard Lean axioms)**:
   - `Cardinal.shelah_cof_countableSubsetPoset_le_succ_of_ssh` (Shelah 1991; Shelah 1994,
     *Cardinal Arithmetic*, Ch. II Theorem 5.4 & Conclusion 5.5, Ch. IX §1 Claims 1.4–1.8;
     Chis–Ferrer–Hernández–Tsaban 2014, *J. Algebra* 420, Lemma 4.2): under
     `Cardinal.ShelahStrongHypothesis`, every uncountable cardinal $\tau > \aleph_0$ of countable
     cofinality $\mathrm{cf}(\tau) = \aleph_0$ satisfies $\mathrm{cof}([\tau]^{\le \omega}) \le
     \tau^+$. Discharged from `PaperLib.SetTheory.Pcf.cof_countableSubsetPoset_le_succ_of_ssh`.
3. **Transfinite-induction dichotomy and $\mathrm{SSH}$ / $\mathrm{GCH}$ consequences**:
   - `Cardinal.cof_countableSubsetPoset_of_ssh_of_cof_ord_eq_aleph0` and
     `Cardinal.shelah_cof_countableSubsetPoset_of_ssh` (proved by transfinite induction on $\tau$
     combining `Cardinal.cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord`, ZFC diagonalization,
     and `Cardinal.shelah_cof_countableSubsetPoset_le_succ_of_ssh`).
   - `Cardinal.cof_fun_nat_finset_of_ssh` and its cofinality-split and $\mathrm{GCH}$ corollaries.

## Main declarations

- `Cardinal.cof_fun_nat_finset_aleph0`,
  `Cardinal.cof_countableSubsetPoset_aleph_one_and_fun_nat_finset`,
  `Cardinal.cof_fun_nat_finset_aleph_one`, `Cardinal.cof_countableSubsetPoset_aleph_nat_succ`,
  `Cardinal.cof_countableSubsetPoset_aleph0_ne_succ`,
  `Cardinal.aleph_omega0_lt_cof_countableSubsetPoset`,
  `Cardinal.succ_aleph_omega0_le_cof_countableSubsetPoset`,
  `Cardinal.succ_aleph_omega0_le_cof_fun_nat_finset`
- `Cardinal.shelah_cof_countableSubsetPoset_le_succ_of_ssh`
- `Cardinal.cof_countableSubsetPoset_of_ssh_of_cof_ord_eq_aleph0`,
  `Cardinal.shelah_cof_countableSubsetPoset_of_ssh`,
  `Cardinal.cof_countableSubsetPoset_of_ssh_of_aleph0_lt_cof_ord`,
  `Cardinal.cof_fun_nat_finset_of_ssh`,
  `Cardinal.cof_fun_nat_finset_of_ssh_of_aleph0_lt_cof_ord`,
  `Cardinal.cof_fun_nat_finset_of_ssh_of_cof_ord_eq_aleph0`,
  `Cardinal.cof_fun_nat_finset_eq_of_ssh_of_cof_le`,
  `Cardinal.cof_countableSubsetPoset_of_gch`, `Cardinal.cof_fun_nat_finset_of_gch`

## References

* Xuan Gong, Dekui Peng, *Cofinal types of topological groups*, arXiv:2605.25445 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

namespace Cardinal

/-! ### Unconditional ZFC base cases and sharpness witnesses -/

section BaseCasesAndSharpness

/-- Unconditional ZFC base case at $\tau = \aleph_0$:
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\aleph_0) = \mathrm{lift}(\mathrm{cof}(\mathbb{N}
\to \mathbb{N}))$. -/
theorem cof_fun_nat_finset_aleph0 :
    Order.cof (ℕ → Finset (ℵ₀ : Cardinal.{u}).ord.ToType) =
      Cardinal.lift.{u} (Order.cof (ℕ → ℕ)) := by
  have h1 : (1 : Cardinal.{u}) ≤ Cardinal.lift.{u} (Order.cof (ℕ → ℕ)) := by
    have hone := Cardinal.one_le_iff_ne_zero.mpr (Order.cof_ne_zero (α := ℕ → ℕ))
    simpa only [Cardinal.lift_one] using Cardinal.lift_le.{u}.mpr hone
  rw [cof_fun_nat_finset_eq_max le_rfl, cof_countableSubsetPoset_aleph0, max_eq_left h1]

/-- Unconditional ZFC base case at $\tau = \aleph_1$:
$\mathrm{cof}([\aleph_1]^{\le \omega}) = \aleph_1$ and
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\aleph_1) =
\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\; \aleph_1)$. -/
theorem cof_countableSubsetPoset_aleph_one_and_fun_nat_finset :
    Order.cof (PaperLib.Order.CountableSubsetPoset (ℵ₁ : Cardinal.{u}).ord.ToType) = ℵ₁ ∧
    Order.cof (ℕ → Finset (ℵ₁ : Cardinal.{u}).ord.ToType) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ))) ℵ₁ := by
  refine ⟨cof_countableSubsetPoset_aleph_one, ?_⟩
  rw [cof_fun_nat_finset_eq_max (aleph0_le_aleph 1), cof_countableSubsetPoset_aleph_one]

/-- Unconditional ZFC computation of $\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\aleph_1)$:
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\aleph_1) =
\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\; \aleph_1)$. -/
theorem cof_fun_nat_finset_aleph_one :
    Order.cof (ℕ → Finset (ℵ₁ : Cardinal.{u}).ord.ToType) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ))) ℵ₁ :=
  cof_countableSubsetPoset_aleph_one_and_fun_nat_finset.2

/-- Unconditional ZFC evaluation at every finite successor aleph $\aleph_{n+1}$
($n \in \mathbb{N}$): $\mathrm{cof}([\aleph_{n+1}]^{\le \omega}) = \aleph_{n+1}$. -/
theorem cof_countableSubsetPoset_aleph_nat_succ (n : ℕ) :
    Order.cof
        (PaperLib.Order.CountableSubsetPoset
          (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType) =
      Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u}) := by
  induction n with
  | zero =>
      have h0 : ((0 + 1 : ℕ) : Ordinal.{u}) = 1 := by simp
      rw [h0]
      exact cof_countableSubsetPoset_aleph_one
  | succ k ih =>
      have hsucc : Cardinal.aleph (((k + 1 + 1 : ℕ) : Ordinal.{u})) =
          Order.succ (Cardinal.aleph ((k + 1 : ℕ) : Ordinal.{u})) := by
        rw [Nat.cast_add, Nat.cast_one, Cardinal.succ_aleph]
      rw [hsucc]
      exact cof_countableSubsetPoset_succ_of_le (aleph0_le_aleph _)
        (ih.le.trans (Order.le_succ _))

/-- Hypothesis-sharpness witness at $\tau = \aleph_0$: although $\mathrm{cf}(\aleph_0) = \aleph_0$,
$\mathrm{cof}([\aleph_0]^{\le \omega}) = 1 \ne \aleph_0^+$, showing that $\aleph_0 < \tau$ is
essential in the countable-cofinality formula $\mathrm{cof}([\tau]^{\le \omega}) = \tau^+$. -/
theorem cof_countableSubsetPoset_aleph0_ne_succ :
    (ℵ₀ : Cardinal.{u}).ord.cof = ℵ₀ ∧
    Order.cof (PaperLib.Order.CountableSubsetPoset (ℵ₀ : Cardinal.{u}).ord.ToType) ≠
      Order.succ (ℵ₀ : Cardinal.{u}) := by
  refine ⟨isRegular_aleph0.cof_ord, ?_⟩
  rw [cof_countableSubsetPoset_aleph0]
  exact (one_lt_aleph0.trans (Order.lt_succ ℵ₀)).ne

/-- Unconditional ZFC sharpness witness at $\tau = \aleph_\omega$:
$\aleph_\omega < \mathrm{cof}([\aleph_\omega]^{\le \omega})$, showing that the
uncountable-cofinality case $\mathrm{cof}([\tau]^{\le \omega}) = \tau$ strictly fails when
$\mathrm{cf}(\tau) = \aleph_0$. -/
theorem aleph_omega0_lt_cof_countableSubsetPoset :
    Cardinal.aleph (ω : Ordinal.{u}) <
      Order.cof
        (PaperLib.Order.CountableSubsetPoset (Cardinal.aleph (ω : Ordinal.{u})).ord.ToType) := by
  refine lt_cof_countableSubsetPoset_of_cof_ord_eq_aleph0 ?_ ?_
  · exact Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos
  · rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

/-- Unconditional ZFC sharpness witness (successor bound) at $\tau = \aleph_\omega$:
$\aleph_\omega^+ \le \mathrm{cof}([\aleph_\omega]^{\le \omega})$. -/
theorem succ_aleph_omega0_le_cof_countableSubsetPoset :
    Order.succ (Cardinal.aleph (ω : Ordinal.{u})) ≤
      Order.cof
        (PaperLib.Order.CountableSubsetPoset (Cardinal.aleph (ω : Ordinal.{u})).ord.ToType) :=
  Order.succ_le_of_lt aleph_omega0_lt_cof_countableSubsetPoset

/-- Unconditional ZFC sharpness witness for the countable power at $\tau = \aleph_\omega$:
$\aleph_\omega^+ \le \mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\aleph_\omega)$. -/
theorem succ_aleph_omega0_le_cof_fun_nat_finset :
    Order.succ (Cardinal.aleph (ω : Ordinal.{u})) ≤
      Order.cof (ℕ → Finset (Cardinal.aleph (ω : Ordinal.{u})).ord.ToType) := by
  rw [cof_fun_nat_finset_eq_max (aleph0_le_aleph _)]
  exact succ_aleph_omega0_le_cof_countableSubsetPoset.trans (le_max_right _ _)

end BaseCasesAndSharpness

/-! ### PCF covering bound at countable cofinality -/

section PcfCoveringBound

/-- **Shelah's PCF Covering Bound at Countable Cofinality under $\mathrm{SSH}$** (Shelah 1991,
*Advances in cardinal arithmetic*, Banff 1991, pp. 355–383; Shelah 1994, *Cardinal Arithmetic*,
Oxford Logic Guides 29, Ch. II Theorem 5.4 & Conclusion 5.5 and Ch. IX §1 Claims 1.4–1.8;
Chis–Ferrer–Hernández–Tsaban 2014, *J. Algebra* 420, pp. 86–119, Lemma 4.2): under Shelah's Strong
Hypothesis (`Cardinal.ShelahStrongHypothesis`), every uncountable cardinal $\tau > \aleph_0$ of
countable cofinality $\mathrm{cf}(\tau) = \aleph_0$ satisfies
$\mathrm{cof}([\tau]^{\le \omega}) \le \tau^+$. -/
theorem shelah_cof_countableSubsetPoset_le_succ_of_ssh {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (_hτ : ℵ₀ < τ) (_hcof : τ.ord.cof = ℵ₀) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ :=
  PaperLib.SetTheory.Pcf.cof_countableSubsetPoset_le_succ_of_ssh hssh τ

end PcfCoveringBound

/-! ### Transfinite-induction dichotomy and corollaries -/

section Corollaries

private lemma aleph0_le_cof_ord_of_aleph0_le {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) :
    ℵ₀ ≤ τ.ord.cof := by
  have hne : Nonempty τ.ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType τ).symm ▸ (aleph0_pos.trans_le hτ).ne')
  have hnomax : NoMaxOrder τ.ord.ToType := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact (isSuccLimit_ord hτ).isSuccPrelimit
  rw [← Ordinal.cof_toType]
  exact Order.aleph0_le_cof

/-- Under Shelah's Strong Hypothesis, if $\aleph_0 < \tau$ and $\mathrm{cf}(\tau) = \aleph_0$,
then $\mathrm{cof}([\tau]^{\le \omega}) = \tau^+$. -/
theorem cof_countableSubsetPoset_of_ssh_of_cof_ord_eq_aleph0 {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hτ : ℵ₀ < τ) (hcof : τ.ord.cof = ℵ₀) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) = Order.succ τ :=
  le_antisymm (shelah_cof_countableSubsetPoset_le_succ_of_ssh hssh hτ hcof)
    (succ_le_cof_countableSubsetPoset_of_cof_ord_eq_aleph0 hτ hcof)

/-- **Shelah's PCF Covering Dichotomy under $\mathrm{SSH}$**: under
`Cardinal.ShelahStrongHypothesis`, for every uncountable cardinal $\tau > \aleph_0$,
$\mathrm{cof}([\tau]^{\le \omega}) = \tau$ if $\aleph_0 < \mathrm{cf}(\tau)$ and
$\mathrm{cof}([\tau]^{\le \omega}) = \tau^+$ otherwise. Proved by transfinite induction on $\tau$
from `cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord` and
`cof_countableSubsetPoset_of_ssh_of_cof_ord_eq_aleph0`. -/
theorem shelah_cof_countableSubsetPoset_of_ssh {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hτ : ℵ₀ < τ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) =
      if ℵ₀ < τ.ord.cof then τ else Order.succ τ := by
  induction τ using WellFoundedLT.induction with
  | ind τ ih =>
    by_cases hcof : ℵ₀ < τ.ord.cof
    · simp only [hcof, ↓reduceIte]
      refine cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord hcof fun μ hμ_lt ↦ ?_
      rcases le_or_gt μ ℵ₀ with hμ_le | hμ_gt
      · have hcnt : Countable μ.ord.ToType :=
          Cardinal.mk_le_aleph0_iff.mp (by rw [mk_ord_toType]; exact hμ_le)
        rw [cof_countableSubsetPoset_of_countable]
        exact Cardinal.one_le_iff_ne_zero.mpr (zero_le.trans_lt (Order.lt_succ μ)).ne'
      · rw [ih μ hμ_lt hμ_gt]
        split_ifs
        · exact Order.le_succ μ
        · exact le_rfl
    · simp only [hcof, ↓reduceIte]
      have hcof_eq : τ.ord.cof = ℵ₀ :=
        le_antisymm (not_lt.mp hcof) (aleph0_le_cof_ord_of_aleph0_le hτ.le)
      exact cof_countableSubsetPoset_of_ssh_of_cof_ord_eq_aleph0 hssh hτ hcof_eq

/-- Under Shelah's Strong Hypothesis, if $\aleph_0 < \mathrm{cf}(\tau)$, then
$\mathrm{cof}([\tau]^{\le \omega}) = \tau$. -/
theorem cof_countableSubsetPoset_of_ssh_of_aleph0_lt_cof_ord {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hcof : ℵ₀ < τ.ord.cof) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) = τ := by
  have hτ : ℵ₀ < τ := hcof.trans_le (Ordinal.cof_ord_le τ)
  rw [shelah_cof_countableSubsetPoset_of_ssh hssh hτ]
  simp only [hcof, ↓reduceIte]

/-- Under Shelah's Strong Hypothesis (`Cardinal.ShelahStrongHypothesis`), the cofinality of
`ℕ → Finset τ.ord.ToType` for any uncountable cardinal $\tau > \aleph_0$ equals
$\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\; \tau)$ when
$\aleph_0 < \mathrm{cf}(\tau)$ and
$\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\; \tau^+)$ when
$\mathrm{cf}(\tau) = \aleph_0$. -/
theorem cof_fun_nat_finset_of_ssh {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hτ : ℵ₀ < τ) :
    Order.cof (ℕ → Finset τ.ord.ToType) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ)))
        (if ℵ₀ < τ.ord.cof then τ else Order.succ τ) := by
  rw [cof_fun_nat_finset_eq_max hτ.le, shelah_cof_countableSubsetPoset_of_ssh hssh hτ]

/-- Under Shelah's Strong Hypothesis, if $\aleph_0 < \mathrm{cf}(\tau)$, then
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\tau) =
\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\; \tau)$. -/
theorem cof_fun_nat_finset_of_ssh_of_aleph0_lt_cof_ord {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hcof : ℵ₀ < τ.ord.cof) :
    Order.cof (ℕ → Finset τ.ord.ToType) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ))) τ := by
  have hτ : ℵ₀ < τ := hcof.trans_le (Ordinal.cof_ord_le τ)
  rw [cof_fun_nat_finset_of_ssh hssh hτ]
  simp only [hcof, ↓reduceIte]

/-- Under Shelah's Strong Hypothesis, if $\aleph_0 < \tau$ and $\mathrm{cf}(\tau) = \aleph_0$, then
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\tau) =
\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\; \tau^+)$. -/
theorem cof_fun_nat_finset_of_ssh_of_cof_ord_eq_aleph0 {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hτ : ℵ₀ < τ) (hcof : τ.ord.cof = ℵ₀) :
    Order.cof (ℕ → Finset τ.ord.ToType) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ))) (Order.succ τ) := by
  rw [cof_fun_nat_finset_of_ssh hssh hτ]
  simp only [hcof, lt_irrefl, ↓reduceIte]

/-- Under Shelah's Strong Hypothesis, if $\aleph_0 < \mathrm{cf}(\tau)$ and
$\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})) \le \tau$, then
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\tau) = \tau$. -/
theorem cof_fun_nat_finset_eq_of_ssh_of_cof_le {τ : Cardinal.{u}}
    (hssh : ShelahStrongHypothesis.{u}) (hcof : ℵ₀ < τ.ord.cof)
    (hdom : Cardinal.lift.{u} (Order.cof (ℕ → ℕ)) ≤ τ) :
    Order.cof (ℕ → Finset τ.ord.ToType) = τ := by
  rw [cof_fun_nat_finset_of_ssh_of_aleph0_lt_cof_ord hssh hcof, max_eq_right hdom]

/-- Under the Generalized Continuum Hypothesis ($\forall \nu \ge \aleph_0,\; 2^\nu = \nu^+$),
$\mathrm{cof}([\tau]^{\le \omega}) = \tau$ if $\aleph_0 < \mathrm{cf}(\tau)$ and $\tau^+$
otherwise, for every $\tau > \aleph_0$. -/
theorem cof_countableSubsetPoset_of_gch
    (hgch : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → (2 : Cardinal.{u}) ^ ν = Order.succ ν)
    {τ : Cardinal.{u}} (hτ : ℵ₀ < τ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) =
      if ℵ₀ < τ.ord.cof then τ else Order.succ τ :=
  shelah_cof_countableSubsetPoset_of_ssh (shelahStrongHypothesis_of_gch hgch) hτ

/-- Under the Generalized Continuum Hypothesis ($\forall \nu \ge \aleph_0,\; 2^\nu = \nu^+$),
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\;\tau)$ is determined explicitly for every
$\tau > \aleph_0$. -/
theorem cof_fun_nat_finset_of_gch
    (hgch : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → (2 : Cardinal.{u}) ^ ν = Order.succ ν)
    {τ : Cardinal.{u}} (hτ : ℵ₀ < τ) :
    Order.cof (ℕ → Finset τ.ord.ToType) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ)))
        (if ℵ₀ < τ.ord.cof then τ else Order.succ τ) :=
  cof_fun_nat_finset_of_ssh (shelahStrongHypothesis_of_gch hgch) hτ

end Corollaries

end Cardinal
