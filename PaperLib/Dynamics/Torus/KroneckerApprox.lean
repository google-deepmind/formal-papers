module

public import PaperLib.Dynamics.Torus.KroneckerClosure

/-!
# Simultaneous Kronecker Diophantine Approximation

This module develops simultaneous Kronecker Diophantine approximation over an arbitrary finite
index type `ι`, bridging modulo-$\mathbb{Z}$ non-resonance (`UnitAddTorus.IsNonResonantModZ`)
with $\mathbb{Q}$-linear independence of $\{1\} \cup \{\theta_j \mid j \in \iota\}$ and deriving
both $\mathbb{N}$-multiplier and $\mathbb{Z}$-multiplier approximation theorems (including
arbitrary base-point shifts and arbitrarily large multipliers) from forward-orbit density on
`UnitAddTorus ι`.

## Main declarations

- `UnitAddTorus.isNonResonantModZ_iff_linearIndependent_option`,
  `UnitAddTorus.isNonResonantModZ_of_linearIndependent_option`,
  `UnitAddTorus.isNonResonantModZ_iff_linearIndependent_cons_one`,
  `UnitAddTorus.isNonResonantModZ_of_linearIndependent_cons_one`
- `UnitAddTorus.exists_nat_abs_add_mul_sub_sub_lt_of_isNonResonantModZ`,
  `UnitAddTorus.exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ`,
  `UnitAddTorus.exists_nat_ge_abs_mul_sub_sub_lt_of_isNonResonantModZ`,
  `UnitAddTorus.exists_int_abs_mul_sub_sub_lt_of_isNonResonantModZ`
- `UnitAddTorus.isNonResonantModZ_iff_forall_exists_nat_abs_mul_sub_sub_lt`,
  `UnitAddTorus.isNonResonantModZ_iff_forall_exists_int_abs_mul_sub_sub_lt`
- `UnitAddTorus.exists_nat_abs_mul_sub_sub_lt`,
  `UnitAddTorus.exists_int_abs_mul_sub_sub_lt`,
  `UnitAddTorus.exists_nat_abs_mul_sub_sub_lt_fin`,
  `UnitAddTorus.exists_int_abs_mul_sub_sub_lt_fin`
- `UnitAddTorus.linearIndependent_cons_one_sqrt_two_fin_one`,
  `UnitAddTorus.exists_nat_abs_mul_sqrt_two_sub_sub_lt_fin_one`,
  `UnitAddTorus.not_exists_int_abs_mul_zero_sub_half_lt`,
  `UnitAddTorus.not_exists_nat_abs_mul_zero_sub_half_lt`,
  `UnitAddTorus.not_exists_int_abs_mul_diag_sqrt_two_sub_lt`

## References

* Antonio Linero Bas, Víctor Mañosa, Daniel Nieves Roldán, *On the accumulation points of
  non-periodic orbits of a difference equation of fourth order*, arXiv:2306.12061 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace UnitAddTorus

section LinearIndependence

variable {ι : Type*} [Fintype ι]

/-- Modulo-`ℤ` non-resonance of `θ : ι → ℝ` over a finite index type `ι` is equivalent to
`ℚ`-linear independence of the family `Option.elim' (1 : ℝ) θ` adjoining `1` to `θ`. -/
theorem isNonResonantModZ_iff_linearIndependent_option {θ : ι → ℝ} :
    IsNonResonantModZ θ ↔ LinearIndependent ℚ (Option.elim' (1 : ℝ) θ) := by
  classical
  rw [isNonResonantModZ_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hθ g hg
    let D : ℕ := ∏ x : Option ι, (g x).den
    let c : Option ι → ℤ := fun x ↦
      ((∏ y ∈ Finset.univ.erase x, (g y).den : ℕ) : ℤ) * (g x).num
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ (g x).den_pos
    have hDc : ∀ x : Option ι, (D : ℚ) * g x = (c x : ℚ) := fun x ↦ by
      dsimp [D, c]
      push_cast
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ x), mul_assoc, Rat.den_mul_eq_num]
    have hDcR : ∀ x : Option ι, (D : ℝ) * (g x : ℝ) = (c x : ℝ) := fun x ↦ by
      exact_mod_cast hDc x
    have hsum_zero : (c none : ℝ) + ∑ j : ι, (c (some j) : ℝ) * θ j = 0 := by
      have hmul : (D : ℝ) * ∑ x : Option ι, g x • Option.elim' (1 : ℝ) θ x = 0 := by
        rw [hg, mul_zero]
      rw [Fintype.sum_option, mul_add, Finset.mul_sum] at hmul
      simp only [Option.elim'_none, Option.elim'_some, Rat.smul_def, mul_one] at hmul
      have hterm : ∀ j : ι, (D : ℝ) * ((g (some j) : ℝ) * θ j) = (c (some j) : ℝ) * θ j :=
        fun j ↦ by rw [← mul_assoc, hDcR (some j)]
      simpa only [hDcR none, hterm] using hmul
    have hγ_zero : (fun j : ι ↦ c (some j)) = 0 := by
      by_contra hne
      exact hθ (fun j ↦ c (some j)) hne (-c none) (by push_cast; linarith)
    have hc_some : ∀ j : ι, c (some j) = 0 := fun j ↦ congr_fun hγ_zero j
    have hc_none : c none = 0 := by
      have h0 : (c none : ℝ) = 0 := by simpa [hc_some] using hsum_zero
      exact_mod_cast h0
    have hc_zero : ∀ x : Option ι, c x = 0 := fun x ↦ by
      cases x with
      | none => exact hc_none
      | some j => exact hc_some j
    intro x
    have hmul0 : (D : ℚ) * g x = 0 := by rw [hDc x, hc_zero x, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  · intro hli γ hγ m hm
    let g : Option ι → ℚ := Option.elim' (-m : ℚ) (fun j ↦ (γ j : ℚ))
    have hg_sum : ∑ x : Option ι, g x • Option.elim' (1 : ℝ) θ x = 0 := by
      rw [Fintype.sum_option]
      simp only [g, Option.elim'_none, Option.elim'_some, Rat.smul_def, mul_one, Rat.cast_neg,
        Rat.cast_intCast]
      linarith
    have hg_zero := hli g hg_sum
    exact hγ (funext fun j ↦ by
      have hj : (γ j : ℚ) = 0 := hg_zero (some j)
      exact_mod_cast hj)

/-- If `Option.elim' (1 : ℝ) θ` is `ℚ`-linearly independent over a finite index type `ι`, then
`θ : ι → ℝ` is non-resonant modulo `ℤ^ι`. -/
theorem isNonResonantModZ_of_linearIndependent_option {θ : ι → ℝ}
    (hθ : LinearIndependent ℚ (Option.elim' (1 : ℝ) θ)) : IsNonResonantModZ θ :=
  isNonResonantModZ_iff_linearIndependent_option.mpr hθ

/-- On `Fin k`, modulo-`ℤ` non-resonance of `θ : Fin k → ℝ` is equivalent to `ℚ`-linear
independence of `Fin.cons (1 : ℝ) θ : Fin (k + 1) → ℝ`. -/
theorem isNonResonantModZ_iff_linearIndependent_cons_one {k : ℕ} {θ : Fin k → ℝ} :
    IsNonResonantModZ θ ↔ LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) := by
  rw [isNonResonantModZ_iff_linearIndependent_option]
  have hcomp : Fin.cons (1 : ℝ) θ ∘ (finSuccEquiv k).symm = Option.elim' (1 : ℝ) θ := by
    ext x
    cases x <;> simp
  rw [← hcomp]
  exact linearIndependent_equiv (finSuccEquiv k).symm

/-- On `Fin k`, if `Fin.cons (1 : ℝ) θ` is `ℚ`-linearly independent, then `θ` is non-resonant
modulo `ℤ^k`. -/
theorem isNonResonantModZ_of_linearIndependent_cons_one {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) : IsNonResonantModZ θ :=
  isNonResonantModZ_iff_linearIndependent_cons_one.mpr hθ

end LinearIndependence

section SimultaneousApproximation

variable {ι : Type*} [Fintype ι]

/-- **Simultaneous Kronecker Diophantine approximation** with base point `β`: if `θ : ι → ℝ`
over a finite index type `ι` is non-resonant modulo `ℤ^ι`, then for every base vector `β : ι → ℝ`,
target `α : ι → ℝ`, and tolerance `ε > 0`, there exist `q : ℕ` and `p : ι → ℤ` such that
`|β j + q * θ j - p j - α j| < ε` for all `j : ι`. -/
theorem exists_nat_abs_add_mul_sub_sub_lt_of_isNonResonantModZ {θ : ι → ℝ}
    (hθ : IsNonResonantModZ θ) (β α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : ι → ℤ), ∀ j : ι, |β j + (q : ℝ) * θ j - (p j : ℝ) - α j| < ε := by
  let V : Set (ι → ℝ) := {y : ι → ℝ | ∀ j : ι, |y j - α j| < ε}
  have hV_open : IsOpen V := by
    have hV_eq : V = ⋂ j : ι, {y : ι → ℝ | |y j - α j| < ε} := by
      ext y; simp [V]
    rw [hV_eq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((continuous_apply j).sub continuous_const).abs continuous_const
  have hU_open : IsOpen (torusMk '' V) := isOpenQuotientMap_torusMk.isOpenMap V hV_open
  have hU_nonempty : (torusMk '' V).Nonempty :=
    ⟨torusMk α, α, fun j ↦ by simpa using hε, rfl⟩
  obtain ⟨q, y, hyV, hq⟩ :=
    (denseRange_add_nsmul_torusMk_of_isNonResonantModZ hθ (torusMk β)).exists_mem_open
      hU_open hU_nonempty
  have htorus_eq : torusMk y = torusMk (β + q • θ) := by
    rw [torusMk_add, torusMk_nsmul, hq]
  obtain ⟨p, hp⟩ := torusMk_eq_iff.mp htorus_eq
  refine ⟨q, p, fun j ↦ ?_⟩
  have hpj : β j + (q : ℝ) * θ j = y j + (p j : ℝ) := by
    simpa [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] using congr_fun hp j
  have hdiff : β j + (q : ℝ) * θ j - (p j : ℝ) - α j = y j - α j := by linarith
  rw [hdiff]
  exact hyV j

/-- **Simultaneous Kronecker Diophantine approximation** (`ℕ`-multiplier form): if `θ : ι → ℝ`
over a finite index type `ι` is non-resonant modulo `ℤ^ι`, then for every `α : ι → ℝ` and
`ε > 0`, there exist `q : ℕ` and `p : ι → ℤ` such that `|q * θ j - p j - α j| < ε` for all
`j : ι`. -/
theorem exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ {θ : ι → ℝ}
    (hθ : IsNonResonantModZ θ) (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε := by
  obtain ⟨q, p, hqp⟩ := exists_nat_abs_add_mul_sub_sub_lt_of_isNonResonantModZ hθ 0 α hε
  exact ⟨q, p, fun j ↦ by simpa using hqp j⟩

/-- **Simultaneous Kronecker Diophantine approximation** with arbitrarily large `q ≥ N`: if
`θ : ι → ℝ` over a finite index type `ι` is non-resonant modulo `ℤ^ι`, then for every `N : ℕ`,
`α : ι → ℝ`, and `ε > 0`, there exist `q : ℕ` with `N ≤ q` and `p : ι → ℤ` such that
`|q * θ j - p j - α j| < ε` for all `j : ι`. -/
theorem exists_nat_ge_abs_mul_sub_sub_lt_of_isNonResonantModZ {θ : ι → ℝ}
    (hθ : IsNonResonantModZ θ) (N : ℕ) (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : ι → ℤ), N ≤ q ∧ ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε := by
  obtain ⟨r, p, hrp⟩ := exists_nat_abs_add_mul_sub_sub_lt_of_isNonResonantModZ hθ
    (fun j ↦ (N : ℝ) * θ j) α hε
  refine ⟨N + r, p, Nat.le_add_right N r, fun j ↦ ?_⟩
  have hmul : ((N + r : ℕ) : ℝ) * θ j = (N : ℝ) * θ j + (r : ℝ) * θ j := by
    push_cast; ring
  rw [hmul]
  exact hrp j

/-- **Simultaneous Kronecker Diophantine approximation** (`ℤ`-multiplier form): if `θ : ι → ℝ`
over a finite index type `ι` is non-resonant modulo `ℤ^ι`, then for every `α : ι → ℝ` and
`ε > 0`, there exist `q : ℤ` and `p : ι → ℤ` such that `|q * θ j - p j - α j| < ε` for all
`j : ι`. -/
theorem exists_int_abs_mul_sub_sub_lt_of_isNonResonantModZ {θ : ι → ℝ}
    (hθ : IsNonResonantModZ θ) (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℤ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε := by
  obtain ⟨q, p, hqp⟩ := exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ hθ α hε
  exact ⟨(q : ℤ), p, fun j ↦ by simpa using hqp j⟩

private lemma half_le_abs_int_sub_half (k : ℤ) : (1 / 2 : ℝ) ≤ |(k : ℝ) - 1 / 2| := by
  have h1 : (1 : ℤ) ≤ |2 * k - 1| := Int.one_le_abs (by omega)
  have h1R : (1 : ℝ) ≤ |(2 * (k : ℝ) - 1)| := by exact_mod_cast h1
  have h2 : |(2 * (k : ℝ) - 1)| = 2 * |(k : ℝ) - 1 / 2| := by
    rw [show (2 * (k : ℝ) - 1) = 2 * ((k : ℝ) - 1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma isNonResonantModZ_of_forall_exists_int_abs_mul_sub_sub_lt {θ : ι → ℝ}
    (h : ∀ (α : ι → ℝ) {ε : ℝ}, 0 < ε →
      ∃ (q : ℤ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε) :
    IsNonResonantModZ θ := by
  classical
  rw [isNonResonantModZ_iff]
  intro γ hγ m hm
  have hex : ∃ j₀ : ι, γ j₀ ≠ 0 := by
    by_contra! hall
    exact hγ (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  let α : ι → ℝ := fun j ↦ if j = j₀ then 1 / (2 * (γ j₀ : ℝ)) else 0
  have hγα : ∑ j : ι, (γ j : ℝ) * α j = 1 / 2 := by
    rw [Finset.sum_eq_single j₀]
    · simp only [α, ↓reduceIte]
      have hj₀R : (γ j₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
      field_simp [hj₀R]
    · intro j _ hj; simp [α, hj]
    · simp
  let S : ℝ := ∑ j : ι, |(γ j : ℝ)|
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hj₀))
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (γ j : ℝ)) (Finset.mem_univ j₀))
  obtain ⟨q, p, hqp⟩ := h α (show (0 : ℝ) < 1 / (4 * S) by positivity)
  let k : ℤ := q * m - ∑ j : ι, γ j * p j
  have hid : (k : ℝ) - 1 / 2 = ∑ j : ι, (γ j : ℝ) * ((q : ℝ) * θ j - (p j : ℝ) - α j) := by
    calc (k : ℝ) - 1 / 2
        = (q : ℝ) * (m : ℝ) - (∑ j : ι, (γ j : ℝ) * (p j : ℝ)) - 1 / 2 := by
            simp [k]
      _ = (q : ℝ) * (∑ j : ι, (γ j : ℝ) * θ j) - (∑ j : ι, (γ j : ℝ) * (p j : ℝ)) -
            (∑ j : ι, (γ j : ℝ) * α j) := by rw [hm, hγα]
      _ = ∑ j : ι, (γ j : ℝ) * ((q : ℝ) * θ j - (p j : ℝ) - α j) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : |(k : ℝ) - 1 / 2| ≤ 1 / 4 := by
    calc |(k : ℝ) - 1 / 2|
        = |∑ j : ι, (γ j : ℝ) * ((q : ℝ) * θ j - (p j : ℝ) - α j)| := by rw [hid]
      _ ≤ ∑ j : ι, |(γ j : ℝ) * ((q : ℝ) * θ j - (p j : ℝ) - α j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ι, |(γ j : ℝ)| * (1 / (4 * S)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hqp j).le (abs_nonneg _)
      _ = S * (1 / (4 * S)) := by rw [← Finset.sum_mul]
      _ = 1 / 4 := by field_simp [hS_pos.ne']
  linarith [half_le_abs_int_sub_half k]

/-- Characterization of `UnitAddTorus.IsNonResonantModZ θ` by simultaneous Kronecker Diophantine
approximation with `ℤ` multipliers. -/
theorem isNonResonantModZ_iff_forall_exists_int_abs_mul_sub_sub_lt {θ : ι → ℝ} :
    IsNonResonantModZ θ ↔
      ∀ (α : ι → ℝ) {ε : ℝ}, 0 < ε →
        ∃ (q : ℤ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε :=
  ⟨fun hθ α _ hε ↦ exists_int_abs_mul_sub_sub_lt_of_isNonResonantModZ hθ α hε,
    isNonResonantModZ_of_forall_exists_int_abs_mul_sub_sub_lt⟩

/-- Characterization of `UnitAddTorus.IsNonResonantModZ θ` by simultaneous Kronecker Diophantine
approximation with `ℕ` multipliers. -/
theorem isNonResonantModZ_iff_forall_exists_nat_abs_mul_sub_sub_lt {θ : ι → ℝ} :
    IsNonResonantModZ θ ↔
      ∀ (α : ι → ℝ) {ε : ℝ}, 0 < ε →
        ∃ (q : ℕ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε :=
  ⟨fun hθ α _ hε ↦ exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ hθ α hε,
    fun h ↦ isNonResonantModZ_of_forall_exists_int_abs_mul_sub_sub_lt fun α _ hε ↦ by
      obtain ⟨q, p, hqp⟩ := h α hε
      exact ⟨(q : ℤ), p, fun j ↦ by simpa using hqp j⟩⟩

end SimultaneousApproximation

section LinearIndependentApprox

/-- **Simultaneous Kronecker Diophantine approximation** (`ℕ`-multiplier form under `ℚ`-linear
independence): if `Option.elim' (1 : ℝ) θ` is `ℚ`-linearly independent over a finite index type
`ι`, then for every `α : ι → ℝ` and `ε > 0`, there exist `q : ℕ` and `p : ι → ℤ` such that
`|q * θ j - p j - α j| < ε` for all `j : ι`. -/
theorem exists_nat_abs_mul_sub_sub_lt {ι : Type*} [Finite ι] {θ : ι → ℝ}
    (hθ : LinearIndependent ℚ (Option.elim' (1 : ℝ) θ)) (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε := by
  cases nonempty_fintype ι
  exact exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ
    (isNonResonantModZ_of_linearIndependent_option hθ) α hε

/-- **Simultaneous Kronecker Diophantine approximation** (`ℤ`-multiplier form under `ℚ`-linear
independence): if `Option.elim' (1 : ℝ) θ` is `ℚ`-linearly independent over a finite index type
`ι`, then for every `α : ι → ℝ` and `ε > 0`, there exist `q : ℤ` and `p : ι → ℤ` such that
`|q * θ j - p j - α j| < ε` for all `j : ι`. -/
theorem exists_int_abs_mul_sub_sub_lt {ι : Type*} [Finite ι] {θ : ι → ℝ}
    (hθ : LinearIndependent ℚ (Option.elim' (1 : ℝ) θ)) (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℤ) (p : ι → ℤ), ∀ j : ι, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε := by
  cases nonempty_fintype ι
  exact exists_int_abs_mul_sub_sub_lt_of_isNonResonantModZ
    (isNonResonantModZ_of_linearIndependent_option hθ) α hε

/-- **Simultaneous Kronecker Diophantine approximation** on `Fin k` (`ℕ`-multiplier form): if
`Fin.cons (1 : ℝ) θ` is `ℚ`-linearly independent, then for every `α : Fin k → ℝ` and `ε > 0`,
there exist `q : ℕ` and `p : Fin k → ℤ` such that `|q * θ j - p j - α j| < ε` for all
`j : Fin k`. -/
theorem exists_nat_abs_mul_sub_sub_lt_fin {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (α : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : Fin k → ℤ), ∀ j : Fin k, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε :=
  exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ
    (isNonResonantModZ_of_linearIndependent_cons_one hθ) α hε

/-- **Simultaneous Kronecker Diophantine approximation** on `Fin k` (`ℤ`-multiplier form): if
`Fin.cons (1 : ℝ) θ` is `ℚ`-linearly independent, then for every `α : Fin k → ℝ` and `ε > 0`,
there exist `q : ℤ` and `p : Fin k → ℤ` such that `|q * θ j - p j - α j| < ε` for all
`j : Fin k`. -/
theorem exists_int_abs_mul_sub_sub_lt_fin {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (α : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℤ) (p : Fin k → ℤ), ∀ j : Fin k, |(q : ℝ) * θ j - (p j : ℝ) - α j| < ε :=
  exists_int_abs_mul_sub_sub_lt_of_isNonResonantModZ
    (isNonResonantModZ_of_linearIndependent_cons_one hθ) α hε

end LinearIndependentApprox

section Witnesses

/-- Concrete `ℚ`-linear independence witness on `Fin 1`: the family `Fin.cons (1 : ℝ) (fun _ ↦ √2)`
(i.e. `![1, √2]`) is `ℚ`-linearly independent. -/
theorem linearIndependent_cons_one_sqrt_two_fin_one :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun _ : Fin 1 ↦ √2)) :=
  isNonResonantModZ_iff_linearIndependent_cons_one.mp isNonResonantModZ_const_sqrt_two_fin_one

/-- Positive witness for simultaneous Kronecker approximation on `Fin 1`: multiples of `√2`
approximate every target `α : Fin 1 → ℝ` modulo `ℤ` within any tolerance `ε > 0`. -/
theorem exists_nat_abs_mul_sqrt_two_sub_sub_lt_fin_one (α : Fin 1 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : Fin 1 → ℤ), ∀ j : Fin 1, |(q : ℝ) * √2 - (p j : ℝ) - α j| < ε :=
  exists_nat_abs_mul_sub_sub_lt_fin linearIndependent_cons_one_sqrt_two_fin_one α hε

/-- Sharpness witness (`ℤ` multipliers): simultaneous Kronecker approximation fails at the
resonant frequency `θ = 0 : Fin 1 → ℝ` for target `α = fun _ ↦ 1 / 2` and tolerance `ε = 1 / 4`. -/
theorem not_exists_int_abs_mul_zero_sub_half_lt :
    ¬ ∃ (q : ℤ) (p : Fin 1 → ℤ),
      ∀ j : Fin 1, |(q : ℝ) * (0 : Fin 1 → ℝ) j - (p j : ℝ) - (1 / 2 : ℝ)| < 1 / 4 := by
  rintro ⟨q, p, hqp⟩
  have h0 : |((-p 0 : ℤ) : ℝ) - 1 / 2| < 1 / 4 := by
    have htmp := hqp 0
    simp only [Pi.zero_apply, mul_zero, zero_sub] at htmp
    simpa using htmp
  linarith [half_le_abs_int_sub_half (-p 0)]

/-- Sharpness witness (`ℕ` multipliers): simultaneous Kronecker approximation fails at the
resonant frequency `θ = 0 : Fin 1 → ℝ` for target `α = fun _ ↦ 1 / 2` and tolerance `ε = 1 / 4`. -/
theorem not_exists_nat_abs_mul_zero_sub_half_lt :
    ¬ ∃ (q : ℕ) (p : Fin 1 → ℤ),
      ∀ j : Fin 1, |(q : ℝ) * (0 : Fin 1 → ℝ) j - (p j : ℝ) - (1 / 2 : ℝ)| < 1 / 4 := by
  rintro ⟨q, p, hqp⟩
  exact not_exists_int_abs_mul_zero_sub_half_lt ⟨(q : ℤ), p, fun j ↦ by simpa using hqp j⟩

/-- Multi-dimensional sharpness witness: coordinatewise irrationality does not suffice for
simultaneous Kronecker approximation, as `θ = ![√2, √2] : Fin 2 → ℝ` cannot approximate
`α = ![0, 1 / 2]` within `ε = 1 / 4`. -/
theorem not_exists_int_abs_mul_diag_sqrt_two_sub_lt :
    ¬ ∃ (q : ℤ) (p : Fin 2 → ℤ),
      ∀ j : Fin 2, |(q : ℝ) * (![√2, √2] : Fin 2 → ℝ) j - (p j : ℝ) - (![0, 1 / 2] : Fin 2 → ℝ) j| <
        1 / 4 := by
  rintro ⟨q, p, hqp⟩
  have h0 : |(q : ℝ) * √2 - (p 0 : ℝ)| < 1 / 4 := by simpa using hqp 0
  have h1 : |(q : ℝ) * √2 - (p 1 : ℝ) - 1 / 2| < 1 / 4 := by simpa using hqp 1
  have hsub : |((p 0 - p 1 : ℤ) : ℝ) - 1 / 2| < 1 / 2 := by
    calc |((p 0 - p 1 : ℤ) : ℝ) - 1 / 2|
        = |((q : ℝ) * √2 - (p 1 : ℝ) - 1 / 2) - ((q : ℝ) * √2 - (p 0 : ℝ))| := by
            push_cast; ring_nf
      _ ≤ |(q : ℝ) * √2 - (p 1 : ℝ) - 1 / 2| + |(q : ℝ) * √2 - (p 0 : ℝ)| := abs_sub _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add h1 h0
      _ = 1 / 2 := by norm_num
  linarith [half_le_abs_int_sub_half (p 0 - p 1)]

end Witnesses

end UnitAddTorus
