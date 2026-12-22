module

public import PaperLib.Algebra.LieSuperalgebra.WeylGroupoid
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod

/-!
# Orbit Finiteness for the Sergeev-Veselov Weyl Groupoid Action

This module proves the Sergeev-Veselov orbit finiteness theorem for the deformed Weyl
groupoid action on $\mathbb{k}^{n|m}$ under standard Lean axioms together with its canonical
parameter predicate, scaled and isotropic-subgroupoid corollaries, infinite-orbit uniqueness
conjecture, and unconditional boundary, infinite-orbit, and positive-characteristic sharpness
results:

1. **Negative-special parameter predicate and base vector**:
   `IsNegativeSpecial 𝕜 n m κ` ($\kappa = -p/q$ with $1 \le p \le m$, $1 \le q \le n$,
   $\gcd(p, q) = 1$), its characteristic-zero rational characterization
   `isNegativeSpecial_neg_div_iff`, and the canonical base supervector `baseLambda0SuperVec`
   with $\Lambda_0 = (m(n-1), \dots, 0 \mid 0, \dots, n(m-1))$.
2. **Sergeev-Veselov finiteness theorem and corollaries**:
   `svWeylAction_all_orbits_finite_iff` (valid over any characteristic-zero field for
   $\kappa \neq 0$) and `sergeevVeselov_all_orbits_finite_iff` stating Theorem 1.1 of Sergeev
   and Veselov (2017) over any algebraically closed field of characteristic zero, plus the
   deductions `svTIsoAction_all_orbits_finite_iff`, `svScaledWeylAction_all_orbits_finite_iff`,
   `svScaledAction_all_orbits_finite_iff`, and `svScaledAction_nat_all_orbits_finite_iff`.
3. **Open conjecture on infinite orbits**:
   the canonical predicate `InfiniteOrbitConjecture 𝕜 n m` asserting that for coprime $n, m > 0$
   over an algebraically closed field of characteristic zero, every infinite $\mathfrak{W}$-orbit
   for `svScaledWeylAction 𝕜 n m m n` meets a constant translate of `baseLambda0SuperVec 𝕜 n m`.
4. **Unconditional theorems under standard Lean axioms**:
   finite orbits for $n = 0$ (`svWeylAction_all_orbits_finite_of_zero_left`), $m = 0$
   (`svWeylAction_all_orbits_finite_of_zero_right`), and $(n, m) = (1, 1)$ with $\kappa \neq -1$
   (`svWeylAction_one_one_all_orbits_finite`); an explicit infinite-orbit witness at
   $(1, 1, -1)$ in characteristic zero (`not_svWeylAction_all_orbits_finite_one_one_neg_one`); and
   a characteristic-2 sharpness counterexample over `AlgebraicClosure (ZMod 2)` showing the
   necessity of `[CharZero 𝕜]` (`svWeylAction_all_orbits_finite_char_two`).

## Main declarations

- `LieSuperalgebra.IsNegativeSpecial`, `LieSuperalgebra.isNegativeSpecial_def`,
  `LieSuperalgebra.isNegativeSpecial_neg_div_iff`, `LieSuperalgebra.baseLambda0SuperVec`,
  `LieSuperalgebra.baseLambda0SuperVec_fst`, `LieSuperalgebra.baseLambda0SuperVec_snd`.
- `LieSuperalgebra.svWeylAction_all_orbits_finite_iff`,
  `LieSuperalgebra.sergeevVeselov_all_orbits_finite_iff`,
  `LieSuperalgebra.svTIsoAction_all_orbits_finite_iff`,
  `LieSuperalgebra.svScaledWeylAction_all_orbits_finite_iff`,
  `LieSuperalgebra.svScaledAction_all_orbits_finite_iff`,
  `LieSuperalgebra.svScaledAction_nat_all_orbits_finite_iff`.
- `LieSuperalgebra.InfiniteOrbitConjecture`, `LieSuperalgebra.infiniteOrbitConjecture_def`.
- `LieSuperalgebra.svWeylAction_all_orbits_finite_of_zero_left`,
  `LieSuperalgebra.svWeylAction_all_orbits_finite_of_zero_right`,
  `LieSuperalgebra.svWeylAction_one_one_all_orbits_finite`,
  `LieSuperalgebra.not_svWeylAction_all_orbits_finite_one_one_neg_one`,
  `LieSuperalgebra.svWeylAction_all_orbits_finite_char_two`.

## References

* Ian M. Musson, *Young diagrams, deformed Calogero-Moser systems and Cayley graphs*,
  arXiv:2412.16259 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LieSuperalgebra

open CategoryTheory

section NegativeSpecialAndBase

universe u

/-- A scalar $\kappa \in \mathbb{k}$ is *negative special* for $\mathfrak{gl}(n|m)$ when there
exist coprime integers $1 \le p \le m$ and $1 \le q \le n$ such that $q \kappa = -p$. -/
def IsNegativeSpecial (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) : Prop :=
  ∃ p q : ℕ, 1 ≤ p ∧ p ≤ m ∧ 1 ≤ q ∧ q ≤ n ∧ Nat.Coprime p q ∧ (q : 𝕜) * κ = -(p : 𝕜)

/-- Definitional unfolding of `IsNegativeSpecial`. -/
theorem isNegativeSpecial_def (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) :
    IsNegativeSpecial 𝕜 n m κ ↔
      ∃ p q : ℕ, 1 ≤ p ∧ p ≤ m ∧ 1 ≤ q ∧ q ≤ n ∧ Nat.Coprime p q ∧ (q : 𝕜) * κ = -(p : 𝕜) :=
  Iff.rfl

@[simp]
theorem not_isNegativeSpecial_zero_left (𝕜 : Type u) [Ring 𝕜] (m : ℕ) (κ : 𝕜) :
    ¬ IsNegativeSpecial 𝕜 0 m κ := by
  rintro ⟨_, q, _, _, hq1, hq0, _⟩
  omega

@[simp]
theorem not_isNegativeSpecial_zero_right (𝕜 : Type u) [Ring 𝕜] (n : ℕ) (κ : 𝕜) :
    ¬ IsNegativeSpecial 𝕜 n 0 κ := by
  rintro ⟨p, _, hp1, hp0, _⟩
  omega

theorem isNegativeSpecial_one_one_iff (𝕜 : Type u) [Ring 𝕜] (κ : 𝕜) :
    IsNegativeSpecial 𝕜 1 1 κ ↔ κ = -1 := by
  constructor
  · rintro ⟨p, q, hp1, hp2, hq1, hq2, _, hmul⟩
    have hp : p = 1 := by omega
    have hq : q = 1 := by omega
    subst hp hq
    simpa using hmul
  · intro h
    refine ⟨1, 1, le_refl 1, le_refl 1, le_refl 1, le_refl 1, Nat.coprime_one_left 1, ?_⟩
    simp [h]

/-- Over a characteristic-zero field `𝕜`, `-p / q` (with `0 < p`, `0 < q`, `Nat.Coprime p q`)
is negative special for `(n, m)` if and only if `p ≤ m` and `q ≤ n`. -/
theorem isNegativeSpecial_neg_div_iff (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] (n m : ℕ)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    IsNegativeSpecial 𝕜 n m (-((p : 𝕜) / (q : 𝕜))) ↔ p ≤ m ∧ q ≤ n := by
  have hq0 : (q : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨p', q', hp'1, hp'm, hq'1, hq'n, hcop', hmul⟩
    have hcast : (q' : 𝕜) * (p : 𝕜) = (p' : 𝕜) * (q : 𝕜) := by
      have hmul' : (q' : 𝕜) * (-(p : 𝕜) / (q : 𝕜)) = -(p' : 𝕜) := by
        simpa [neg_div] using hmul
      have hscaled := congrArg (fun x ↦ x * (q : 𝕜)) hmul'
      rw [mul_assoc, div_mul_cancel₀ _ hq0] at hscaled
      simp only [mul_neg, neg_mul, neg_inj] at hscaled
      exact hscaled
    have hnat : q' * p = p' * q := by
      exact_mod_cast hcast
    have hp_dvd : p ∣ p' := hcop.dvd_of_dvd_mul_right ⟨q', by linarith⟩
    have hp'_dvd : p' ∣ p := hcop'.dvd_of_dvd_mul_right ⟨q, by linarith⟩
    have hp_eq : p' = p := Nat.dvd_antisymm hp'_dvd hp_dvd
    subst hp_eq
    have hq_eq : q' = q := Nat.eq_of_mul_eq_mul_right hp (by linarith)
    subst hq_eq
    exact ⟨hp'm, hq'n⟩
  · rintro ⟨hpm, hqn⟩
    refine ⟨p, q, hp, hpm, hq, hqn, hcop, ?_⟩
    rw [mul_neg, mul_div_cancel₀ _ hq0]

/-- Canonical base supervector $\Lambda_0 = (m(n-1), \dots, m, 0 \mid 0, n, \dots, n(m-1)) \in
\mathbb{k}^{n|m}$ for the scaled Sergeev-Veselov action at $(p, q) = (m, n)$. -/
def baseLambda0SuperVec (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) : SuperVec 𝕜 n m :=
  (fun i ↦ (m : 𝕜) * ((n : 𝕜) - 1 - (i.val : 𝕜)), fun j ↦ (n : 𝕜) * (j.val : 𝕜))

/-- Unfolding of `baseLambda0SuperVec`. -/
theorem baseLambda0SuperVec_def (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) :
    baseLambda0SuperVec 𝕜 n m =
      (fun i ↦ (m : 𝕜) * ((n : 𝕜) - 1 - (i.val : 𝕜)), fun j ↦ (n : 𝕜) * (j.val : 𝕜)) := by rfl

/-- First component of `baseLambda0SuperVec`. -/
@[simp, grind =]
theorem baseLambda0SuperVec_fst (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (i : Fin n) :
    (baseLambda0SuperVec 𝕜 n m).1 i = (m : 𝕜) * ((n : 𝕜) - 1 - (i.val : 𝕜)) := by rfl

/-- Second component of `baseLambda0SuperVec`. -/
@[simp, grind =]
theorem baseLambda0SuperVec_snd (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (j : Fin m) :
    (baseLambda0SuperVec 𝕜 n m).2 j = (n : 𝕜) * (j.val : 𝕜) := by rfl

end NegativeSpecialAndBase

section SergeevVeselovProof

universe u

private def svBoundaryCount {𝕜 : Type u} [Ring 𝕜] [DecidableEq 𝕜] {n m : ℕ}
    (κ : 𝕜) (Λ : SuperVec 𝕜 n m) (v : 𝕜) : ℤ :=
  (∑ i : Fin n, ((if Λ.1 i = v then (1 : ℤ) else 0) -
      (if Λ.1 i - κ = v then 1 else 0))) +
    (∑ j : Fin m, ((if Λ.2 j + 1 = v then (1 : ℤ) else 0) -
      (if Λ.2 j = v then 1 else 0)))

private def svEdgeSrc {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (Λ : SuperVec 𝕜 n m) :
    Fin n ⊕ Fin m → 𝕜 :=
  Sum.elim (fun i ↦ Λ.1 i - κ) (fun j ↦ Λ.2 j)

private def svEdgeTgt {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (Λ : SuperVec 𝕜 n m) :
    Fin n ⊕ Fin m → 𝕜 :=
  Sum.elim (fun i ↦ Λ.1 i) (fun j ↦ Λ.2 j + 1)

private theorem svBoundaryCount_svTIsoStep {𝕜 : Type u} [CommRing 𝕜] [DecidableEq 𝕜] {n m : ℕ}
    (κ : 𝕜) (r : IsoRoot n m) (Λ : SuperVec 𝕜 n m) (h : Λ ∈ svTIsoHyperplane 𝕜 n m κ r)
    (v : 𝕜) :
    svBoundaryCount κ (svTIsoStep κ r Λ) v = svBoundaryCount κ Λ v := by
  rcases r with ⟨b, i₀, j₀⟩
  let fX : 𝕜 → ℤ := fun x ↦ (if x = v then 1 else 0) - (if x - κ = v then 1 else 0)
  let fY : 𝕜 → ℤ := fun y ↦ (if y + 1 = v then 1 else 0) - (if y = v then 1 else 0)
  have hL : ∀ i ∈ Finset.univ.erase i₀,
      fX ((svTIsoStep κ ⟨b, i₀, j₀⟩ Λ).1 i) = fX (Λ.1 i) := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    cases b <;> simp [svTIsoStep_def, svTIsoRootVec_def, hne]
  have hR : ∀ j ∈ Finset.univ.erase j₀,
      fY ((svTIsoStep κ ⟨b, i₀, j₀⟩ Λ).2 j) = fY (Λ.2 j) := by
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    cases b <;> simp [svTIsoStep_def, svTIsoRootVec_def, hne]
  change (∑ i : Fin n, fX ((svTIsoStep κ ⟨b, i₀, j₀⟩ Λ).1 i)) +
      (∑ j : Fin m, fY ((svTIsoStep κ ⟨b, i₀, j₀⟩ Λ).2 j)) =
    (∑ i : Fin n, fX (Λ.1 i)) + (∑ j : Fin m, fY (Λ.2 j))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  have hpair : fX ((svTIsoStep κ ⟨b, i₀, j₀⟩ Λ).1 i₀) +
      fY ((svTIsoStep κ ⟨b, i₀, j₀⟩ Λ).2 j₀) = fX (Λ.1 i₀) + fY (Λ.2 j₀) := by
    rw [svTIsoHyperplane_def, Set.mem_ofPred_eq, superForm_root_eq] at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hi1 : (svTIsoStep κ ⟨false, i₀, j₀⟩ Λ).1 i₀ = Λ.1 i₀ - 1 := by
        simp [svTIsoStep_def, svTIsoRootVec_def]
      have hj1 : (svTIsoStep κ ⟨false, i₀, j₀⟩ Λ).2 j₀ = Λ.2 j₀ + κ := by
        simp [svTIsoStep_def, svTIsoRootVec_def]
      have h_eq : Λ.1 i₀ = Λ.2 j₀ + (1 + κ) := by rw [← h]; abel
      have heq1 : Λ.1 i₀ - 1 = Λ.2 j₀ + κ := by rw [h_eq]; ring
      have heq2 : Λ.1 i₀ - κ = Λ.2 j₀ + 1 := by rw [h_eq]; ring
      have heq3 : Λ.2 j₀ + κ + 1 = Λ.1 i₀ := by rw [h_eq]; ring
      have heq4 : Λ.2 j₀ + κ - κ = Λ.2 j₀ := add_sub_cancel_right _ _
      simp only [fX, fY, hi1, hj1, heq1, heq2, heq3, heq4]
      abel
    · simp only [↓reduceIte] at h
      have hi1 : (svTIsoStep κ ⟨true, i₀, j₀⟩ Λ).1 i₀ = Λ.1 i₀ + 1 := by
        simp [svTIsoStep_def, svTIsoRootVec_def]
      have hj1 : (svTIsoStep κ ⟨true, i₀, j₀⟩ Λ).2 j₀ = Λ.2 j₀ - κ := by
        simp [svTIsoStep_def, svTIsoRootVec_def, sub_eq_add_neg]
      have h_eq : Λ.2 j₀ = Λ.1 i₀ := (sub_eq_zero.mp h).symm
      have heq1 : Λ.1 i₀ + 1 - κ = Λ.1 i₀ - κ + 1 := by ring
      simp only [fX, fY, hi1, hj1, h_eq, heq1]
      abel
  omega

private theorem svBoundaryCount_orbit {𝕜 : Type u} [CommRing 𝕜] [DecidableEq 𝕜] {n m : ℕ}
    (κ : 𝕜) {Λ Λ' : SuperVec 𝕜 n m} (h : Λ' ∈ orbitSet (svTIsoAction 𝕜 n m κ) Λ) (v : 𝕜) :
    svBoundaryCount κ Λ' v = svBoundaryCount κ Λ v := by
  rw [mem_orbitSet_iff, orbitRel_def] at h
  induction h with
  | refl => rfl
  | @tail u w _ hadj ih =>
    rw [cayleyDigraph_adj] at hadj
    rcases hadj with ⟨r, s, f, hu, huw⟩
    rw [svTIsoAction_map_apply] at huw
    rcases f with ⟨b, rfl⟩
    cases b
    · have hEq : w = u := by simpa using huw.symm
      simpa [hEq] using ih
    · have hEq : w = svTIsoStep κ r u := by simpa using huw.symm
      rw [hEq, svBoundaryCount_svTIsoStep κ r u (by simpa [svTIsoAction_obj] using hu) v]
      exact ih

private theorem svBoundaryCount_eq_card_sub {𝕜 : Type u} [Ring 𝕜] [DecidableEq 𝕜] {n m : ℕ}
    (κ : 𝕜) (Λ : SuperVec 𝕜 n m) (v : 𝕜) :
    svBoundaryCount κ Λ v =
      ((Finset.univ.filter (fun e ↦ svEdgeTgt Λ e = v)).card : ℤ) -
        ((Finset.univ.filter (fun e ↦ svEdgeSrc κ Λ e = v)).card : ℤ) := by
  have hT : ((Finset.univ.filter (fun e ↦ svEdgeTgt Λ e = v)).card : ℤ) =
      (∑ i : Fin n, if Λ.1 i = v then (1 : ℤ) else 0) +
        (∑ j : Fin m, if Λ.2 j + 1 = v then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
    · by_cases hx : Λ.1 x = v <;> simp [svEdgeTgt, hx]
    · by_cases hx : Λ.2 x + 1 = v <;> simp [svEdgeTgt, hx]
  have hS : ((Finset.univ.filter (fun e ↦ svEdgeSrc κ Λ e = v)).card : ℤ) =
      (∑ i : Fin n, if Λ.1 i - κ = v then (1 : ℤ) else 0) +
        (∑ j : Fin m, if Λ.2 j = v then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
    · by_cases hx : Λ.1 x - κ = v <;> simp [svEdgeSrc, hx]
    · by_cases hx : Λ.2 x = v <;> simp [svEdgeSrc, hx]
  rw [hT, hS, svBoundaryCount, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact sub_add_sub_comm (α := ℤ) _ _ _ _

private theorem svBoundaryCount_eq_zero_of_not_mem {𝕜 : Type u} [Ring 𝕜] [DecidableEq 𝕜]
    {n m : ℕ} (κ : 𝕜) (Λ : SuperVec 𝕜 n m) {v : 𝕜}
    (h1 : v ∉ Finset.univ.image (svEdgeSrc κ Λ))
    (h2 : v ∉ Finset.univ.image (svEdgeTgt Λ)) :
    svBoundaryCount κ Λ v = 0 := by
  rw [svBoundaryCount_eq_card_sub]
  have f1 : Finset.univ.filter (fun e ↦ svEdgeSrc κ Λ e = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e _ he
    exact h1 (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩)
  have f2 : Finset.univ.filter (fun e ↦ svEdgeTgt Λ e = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e _ he
    exact h2 (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩)
  simp [f1, f2]

private theorem sum_edgeTgt_sub_src_eq_zero {𝕜 : Type u} [CommRing 𝕜] [DecidableEq 𝕜] {n m : ℕ}
    (κ : 𝕜) (Λ : SuperVec 𝕜 n m) (K : Finset 𝕜) (E_K : Finset (Fin n ⊕ Fin m))
    (hsrc : ∀ e, svEdgeSrc κ Λ e ∈ K ↔ e ∈ E_K)
    (htgt : ∀ e, svEdgeTgt Λ e ∈ K ↔ e ∈ E_K)
    (hzero : ∀ v ∈ K, svBoundaryCount κ Λ v = 0) :
    ∑ e ∈ E_K, (svEdgeTgt Λ e - svEdgeSrc κ Λ e) = 0 := by
  have hcard : ∀ v ∈ K,
      (E_K.filter (fun e ↦ svEdgeTgt Λ e = v)).card =
        (E_K.filter (fun e ↦ svEdgeSrc κ Λ e = v)).card := by
    intro v hv
    have hz := hzero v hv
    rw [svBoundaryCount_eq_card_sub] at hz
    have hEq_int : ((Finset.univ.filter (fun e ↦ svEdgeTgt Λ e = v)).card : ℤ) =
        ((Finset.univ.filter (fun e ↦ svEdgeSrc κ Λ e = v)).card : ℤ) :=
      sub_eq_zero.mp hz
    have hEq_nat : (Finset.univ.filter (fun e ↦ svEdgeTgt Λ e = v)).card =
        (Finset.univ.filter (fun e ↦ svEdgeSrc κ Λ e = v)).card :=
      Int.ofNat.inj hEq_int
    have hfT : Finset.univ.filter (fun e ↦ svEdgeTgt Λ e = v) =
        E_K.filter (fun e ↦ svEdgeTgt Λ e = v) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun he ↦ ⟨(htgt e).mp (he ▸ hv), he⟩, fun ⟨_, he⟩ ↦ he⟩
    have hfS : Finset.univ.filter (fun e ↦ svEdgeSrc κ Λ e = v) =
        E_K.filter (fun e ↦ svEdgeSrc κ Λ e = v) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun he ↦ ⟨(hsrc e).mp (he ▸ hv), he⟩, fun ⟨_, he⟩ ↦ he⟩
    rwa [hfT, hfS] at hEq_nat
  have hsumT : ∑ e ∈ E_K, svEdgeTgt Λ e =
      ∑ v ∈ K, ((E_K.filter (fun e ↦ svEdgeTgt Λ e = v)).card : 𝕜) * v := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he ↦ (htgt e).mpr he) (svEdgeTgt Λ)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    trans ∑ _ ∈ E_K.filter (fun e ↦ svEdgeTgt Λ e = v), v
    · exact Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hsumS : ∑ e ∈ E_K, svEdgeSrc κ Λ e =
      ∑ v ∈ K, ((E_K.filter (fun e ↦ svEdgeSrc κ Λ e = v)).card : 𝕜) * v := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he ↦ (hsrc e).mpr he) (svEdgeSrc κ Λ)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    trans ∑ _ ∈ E_K.filter (fun e ↦ svEdgeSrc κ Λ e = v), v
    · exact Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hsumT, hsumS]
  have heq : (∑ v ∈ K, ((E_K.filter (fun e ↦ svEdgeTgt Λ e = v)).card : 𝕜) * v) =
      ∑ v ∈ K, ((E_K.filter (fun e ↦ svEdgeSrc κ Λ e = v)).card : 𝕜) * v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hcard v hv]
  rw [heq, sub_self]

private def IsSVWalk {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (Λ : SuperVec 𝕜 n m) :
    List (Fin n ⊕ Fin m) → 𝕜 → 𝕜 → Prop
  | [], u, v => u = v
  | e :: L, u, v =>
    ∃ w : 𝕜, ((svEdgeSrc κ Λ e = u ∧ svEdgeTgt Λ e = w) ∨
      (svEdgeTgt Λ e = u ∧ svEdgeSrc κ Λ e = w)) ∧ IsSVWalk κ Λ L w v

private theorem isSVWalk_append_iff {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    (Λ : SuperVec 𝕜 n m) (L₁ L₂ : List (Fin n ⊕ Fin m)) (u v : 𝕜) :
    IsSVWalk κ Λ (L₁ ++ L₂) u v ↔ ∃ z : 𝕜, IsSVWalk κ Λ L₁ u z ∧ IsSVWalk κ Λ L₂ z v := by
  induction L₁ generalizing u with
  | nil =>
    simp only [List.nil_append, IsSVWalk]
    exact ⟨fun h ↦ ⟨u, rfl, h⟩, fun ⟨z, huz, hzv⟩ ↦ huz ▸ hzv⟩
  | cons e L₁ ih =>
    simp only [List.cons_append, IsSVWalk]
    constructor
    · rintro ⟨w, he, hrest⟩
      obtain ⟨z, h1, h2⟩ := (ih w).mp hrest
      exact ⟨z, ⟨w, he, h1⟩, h2⟩
    · rintro ⟨z, ⟨w, he, h1⟩, h2⟩
      exact ⟨w, he, (ih w).mpr ⟨z, h1, h2⟩⟩

private theorem isSVWalk_reverse {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    (Λ : SuperVec 𝕜 n m) {L : List (Fin n ⊕ Fin m)} {u v : 𝕜}
    (h : IsSVWalk κ Λ L u v) : IsSVWalk κ Λ L.reverse v u := by
  induction L generalizing u with
  | nil => simpa [IsSVWalk] using h.symm
  | cons e L ih =>
    rcases h with ⟨w, he, hL⟩
    rw [List.reverse_cons, isSVWalk_append_iff]
    refine ⟨w, ih hL, ?_⟩
    rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ⟨u, Or.inr ⟨ht, hs⟩, rfl⟩
    · exact ⟨u, Or.inl ⟨hs, ht⟩, rfl⟩

private theorem exists_nodup_isSVWalk {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    (Λ : SuperVec 𝕜 n m) {L : List (Fin n ⊕ Fin m)} {u v : 𝕜}
    (h : IsSVWalk κ Λ L u v) :
    ∃ L' : List (Fin n ⊕ Fin m), L'.Nodup ∧ IsSVWalk κ Λ L' u v := by
  classical
  induction L generalizing u with
  | nil => exact ⟨[], List.nodup_nil, h⟩
  | cons e L ih =>
    rcases h with ⟨w, he, hL⟩
    obtain ⟨L', hnd, hL'⟩ := ih hL
    by_cases hmem : e ∈ L'
    · obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hmem
      have hnd_eL₂ : (e :: L₂).Nodup :=
        hnd.sublist (List.sublist_append_right L₁ (e :: L₂))
      have hnd_L₂ : L₂.Nodup := (List.nodup_cons.mp hnd_eL₂).2
      rw [isSVWalk_append_iff] at hL'
      rcases hL' with ⟨x₁, _, x₂, he₂, hL₂⟩
      have hxw : x₂ = u ∨ x₂ = w := by
        rcases he with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> rcases he₂ with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
        · exact Or.inr (hx₂.symm.trans hw)
        · exact Or.inl (hx₂.symm.trans hu)
        · exact Or.inl (hx₂.symm.trans hu)
        · exact Or.inr (hx₂.symm.trans hw)
      rcases hxw with hxw | hxw
      · rw [hxw] at hL₂
        exact ⟨L₂, hnd_L₂, hL₂⟩
      · rw [hxw] at hL₂
        exact ⟨e :: L₂, hnd_eL₂, ⟨w, he, hL₂⟩⟩
    · exact ⟨e :: L', List.nodup_cons.mpr ⟨hmem, hnd⟩, ⟨w, he, hL'⟩⟩

private theorem isSVWalk_diff {𝕜 : Type u} [CommRing 𝕜] {n m : ℕ} (κ : 𝕜)
    (Λ : SuperVec 𝕜 n m) {L : List (Fin n ⊕ Fin m)} {u v : 𝕜}
    (h : IsSVWalk κ Λ L u v) :
    ∃ a b : ℤ, a.natAbs ≤ L.length ∧ b.natAbs ≤ L.length ∧
      v = u + (a : 𝕜) + (b : 𝕜) * κ := by
  induction L generalizing u with
  | nil => exact ⟨0, 0, by simp, by simp, by simp [IsSVWalk] at h; simp [h]⟩
  | cons e L ih =>
    rcases h with ⟨w, he, hL⟩
    obtain ⟨a, b, ha, hb, hvw⟩ := ih hL
    simp only [List.length_cons]
    cases e with
    | inl i =>
      rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · have hw : w = u + κ := by
          simp only [svEdgeSrc, svEdgeTgt, Sum.elim_inl] at hs ht
          rw [← ht, ← hs]
          abel
        have hb1 : (b + 1).natAbs ≤ b.natAbs + 1 := by simpa using Int.natAbs_add_le b 1
        refine ⟨a, b + 1, by omega, by omega, ?_⟩
        rw [hvw, hw]
        push_cast
        ring
      · have hw : w = u - κ := by
          simp only [svEdgeSrc, svEdgeTgt, Sum.elim_inl] at hs ht
          rw [← ht, ← hs]
        have hb1 : (b - 1).natAbs ≤ b.natAbs + 1 := by
          simpa [sub_eq_add_neg] using Int.natAbs_add_le b (-1)
        refine ⟨a, b - 1, by omega, by omega, ?_⟩
        rw [hvw, hw]
        push_cast
        ring
    | inr j =>
      rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · have hw : w = u + 1 := by
          simp only [svEdgeSrc, svEdgeTgt, Sum.elim_inr] at hs ht
          rw [← ht, ← hs]
        have ha1 : (a + 1).natAbs ≤ a.natAbs + 1 := by simpa using Int.natAbs_add_le a 1
        refine ⟨a + 1, b, by omega, by omega, ?_⟩
        rw [hvw, hw]
        push_cast
        ring
      · have hw : w = u - 1 := by
          simp only [svEdgeSrc, svEdgeTgt, Sum.elim_inr] at hs ht
          rw [← ht, ← hs]
          abel
        have ha1 : (a - 1).natAbs ≤ a.natAbs + 1 := by
          simpa [sub_eq_add_neg] using Int.natAbs_add_le a (-1)
        refine ⟨a - 1, b, by omega, by omega, ?_⟩
        rw [hvw, hw]
        push_cast
        ring

private theorem isNegativeSpecial_of_not_in_box {𝕜 : Type u} [Field 𝕜] [CharZero 𝕜]
    [DecidableEq 𝕜] {n m : ℕ} {κ : 𝕜} (hκ : κ ≠ 0) (Λ Λ' : SuperVec 𝕜 n m)
    (hc : ∀ v, svBoundaryCount κ Λ' v = svBoundaryCount κ Λ v)
    (v₀ : 𝕜) (hv₀_mem : v₀ ∈ Finset.univ.image (svEdgeSrc κ Λ') ∪ Finset.univ.image (svEdgeTgt Λ'))
    (hv₀_not : ∀ c : 𝕜, svBoundaryCount κ Λ c ≠ 0 →
      ∀ a b : ℤ, a.natAbs ≤ n + m → b.natAbs ≤ n + m →
        v₀ ≠ c + (a : 𝕜) + (b : 𝕜) * κ) :
    IsNegativeSpecial 𝕜 n m κ := by
  let _dec : DecidablePred (fun v : 𝕜 ↦ ∃ L : List (Fin n ⊕ Fin m), IsSVWalk κ Λ' L v₀ v) :=
    Classical.decPred _
  let V : Finset 𝕜 := Finset.univ.image (svEdgeSrc κ Λ') ∪ Finset.univ.image (svEdgeTgt Λ')
  let K : Finset 𝕜 := V.filter (fun v ↦ ∃ L : List (Fin n ⊕ Fin m), IsSVWalk κ Λ' L v₀ v)
  let E_K : Finset (Fin n ⊕ Fin m) := Finset.univ.filter (fun e ↦ svEdgeSrc κ Λ' e ∈ K)
  have hv₀_K : v₀ ∈ K := Finset.mem_filter.mpr ⟨hv₀_mem, ⟨[], rfl⟩⟩
  have hsrc : ∀ e, svEdgeSrc κ Λ' e ∈ K ↔ e ∈ E_K := by
    intro e
    simp [E_K]
  have htgt : ∀ e, svEdgeTgt Λ' e ∈ K ↔ e ∈ E_K := by
    intro e
    rw [← hsrc e]
    have hsV : svEdgeSrc κ Λ' e ∈ V :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
    have htV : svEdgeTgt Λ' e ∈ V :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
    simp only [K, Finset.mem_filter, hsV, htV, true_and]
    constructor
    · rintro ⟨L, hL⟩
      exact ⟨L ++ [e], (isSVWalk_append_iff κ Λ' L [e] v₀ (svEdgeSrc κ Λ' e)).mpr
        ⟨svEdgeTgt Λ' e, hL, ⟨svEdgeSrc κ Λ' e, Or.inr ⟨rfl, rfl⟩, rfl⟩⟩⟩
    · rintro ⟨L, hL⟩
      exact ⟨L ++ [e], (isSVWalk_append_iff κ Λ' L [e] v₀ (svEdgeTgt Λ' e)).mpr
        ⟨svEdgeSrc κ Λ' e, hL, ⟨svEdgeTgt Λ' e, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩⟩
  have hzero : ∀ v ∈ K, svBoundaryCount κ Λ' v = 0 := by
    intro v hv
    rw [hc v]
    by_contra hne
    obtain ⟨L, hL⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨L', hnd, hL'⟩ := exists_nodup_isSVWalk κ Λ' (isSVWalk_reverse κ Λ' hL)
    obtain ⟨a, b, ha, hb, heq⟩ := isSVWalk_diff κ Λ' hL'
    have hlen : L'.length ≤ n + m := by
      simpa [Fintype.card_sum, Fintype.card_fin] using hnd.length_le_card
    exact hv₀_not v hne a b (ha.trans hlen) (hb.trans hlen) heq
  have hsum0 := sum_edgeTgt_sub_src_eq_zero κ Λ' K E_K hsrc htgt hzero
  have hE_ne : E_K.Nonempty := by
    rcases Finset.mem_union.mp hv₀_mem with h1 | h2
    · obtain ⟨e, _, he⟩ := Finset.mem_image.mp h1
      exact ⟨e, (hsrc e).mp (he ▸ hv₀_K)⟩
    · obtain ⟨e, _, he⟩ := Finset.mem_image.mp h2
      exact ⟨e, (htgt e).mp (he ▸ hv₀_K)⟩
  let n' := (Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ E_K)).card
  let m' := (Finset.univ.filter (fun j : Fin m ↦ Sum.inr j ∈ E_K)).card
  have hn'le : n' ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hm'le : m' ≤ m :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hsum_split : ∑ e ∈ E_K, (svEdgeTgt Λ' e - svEdgeSrc κ Λ' e) =
      (n' : 𝕜) * κ + (m' : 𝕜) := by
    have hE_eq : E_K = Finset.univ.filter (fun e ↦ e ∈ E_K) := by
      ext e
      simp
    conv_lhs => rw [hE_eq, Finset.sum_filter, Fintype.sum_sum_type]
    have hL : (∑ i : Fin n, if Sum.inl i ∈ E_K then svEdgeTgt Λ' (Sum.inl i) -
        svEdgeSrc κ Λ' (Sum.inl i) else 0) = (n' : 𝕜) * κ := by
      have h1 : ∀ i : Fin n, (if Sum.inl i ∈ E_K then svEdgeTgt Λ' (Sum.inl i) -
          svEdgeSrc κ Λ' (Sum.inl i) else 0) = if Sum.inl i ∈ E_K then κ else 0 := by
        intro i
        split_ifs <;> simp [svEdgeTgt, svEdgeSrc]
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n']
    have hR : (∑ j : Fin m, if Sum.inr j ∈ E_K then svEdgeTgt Λ' (Sum.inr j) -
        svEdgeSrc κ Λ' (Sum.inr j) else 0) = (m' : 𝕜) := by
      have h1 : ∀ j : Fin m, (if Sum.inr j ∈ E_K then svEdgeTgt Λ' (Sum.inr j) -
          svEdgeSrc κ Λ' (Sum.inr j) else 0) = if Sum.inr j ∈ E_K then (1 : 𝕜) else 0 := by
        intro j
        split_ifs <;> simp [svEdgeTgt, svEdgeSrc]
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [m']
    rw [hL, hR]
  have hlin : (n' : 𝕜) * κ + (m' : 𝕜) = 0 := hsum_split ▸ hsum0
  have hpos_sum : 0 < n' + m' := by
    rcases hE_ne with ⟨e, he⟩
    cases e with
    | inl i =>
      have hi : 0 < n' := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩⟩
      omega
    | inr j =>
      have hj : 0 < m' := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩⟩
      omega
  have hn'pos : 0 < n' := by
    by_contra h0
    have hn0 : n' = 0 := by omega
    rw [hn0, Nat.cast_zero, zero_mul, zero_add] at hlin
    have hm0 : m' = 0 := Nat.cast_eq_zero.mp hlin
    omega
  have hm'pos : 0 < m' := by
    by_contra h0
    have hm0 : m' = 0 := by omega
    rw [hm0, Nat.cast_zero, add_zero, mul_eq_zero] at hlin
    rcases hlin with h0' | hκ0
    · have hn0 : n' = 0 := Nat.cast_eq_zero.mp h0'
      omega
    · exact hκ hκ0
  let g := Nat.gcd m' n'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n' hm'pos
  have hgdvd_m : g ∣ m' := Nat.gcd_dvd_left m' n'
  have hgdvd_n : g ∣ n' := Nat.gcd_dvd_right m' n'
  let p := m' / g
  let q := n' / g
  have hp1 : 1 ≤ p := Nat.div_pos (Nat.le_of_dvd hm'pos hgdvd_m) hgpos
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hn'pos hgdvd_n) hgpos
  have hpm : p ≤ m := (Nat.div_le_self m' g).trans hm'le
  have hqn : q ≤ n := (Nat.div_le_self n' g).trans hn'le
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hgpos
  have hmul : (q : 𝕜) * κ = -(p : 𝕜) := by
    have hg0 : (g : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
    have hm_eq : (m' : 𝕜) = (g : 𝕜) * (p : 𝕜) := by
      exact_mod_cast (Nat.mul_div_cancel' hgdvd_m).symm
    have hn_eq : (n' : 𝕜) = (g : 𝕜) * (q : 𝕜) := by
      exact_mod_cast (Nat.mul_div_cancel' hgdvd_n).symm
    rw [hn_eq, hm_eq] at hlin
    have hfac : (g : 𝕜) * ((q : 𝕜) * κ + (p : 𝕜)) = 0 := by
      linear_combination hlin
    have hsum : (q : 𝕜) * κ + (p : 𝕜) = 0 := (mul_eq_zero.mp hfac).resolve_left hg0
    exact eq_neg_of_add_eq_zero_left hsum
  exact ⟨p, q, hp1, hpm, hq1, hqn, hcop, hmul⟩

private theorem svTIsoAction_all_orbits_finite_of_not_isNegativeSpecial
    {𝕜 : Type u} [Field 𝕜] [CharZero 𝕜] {n m : ℕ} {κ : 𝕜} (hκ : κ ≠ 0)
    (hns : ¬ IsNegativeSpecial 𝕜 n m κ) (Λ : SuperVec 𝕜 n m) :
    (orbitSet (svTIsoAction 𝕜 n m κ) Λ).Finite := by
  classical
  let V₀ : Finset 𝕜 := Finset.univ.image (svEdgeSrc κ Λ) ∪ Finset.univ.image (svEdgeTgt Λ)
  let S₀ : Finset 𝕜 := V₀.filter (fun v ↦ svBoundaryCount κ Λ v ≠ 0)
  let coeffs : Finset ℤ :=
    (Finset.range (n + m + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
      (Finset.range (n + m + 1)).image (fun k : ℕ ↦ -(k : ℤ))
  let B : Finset 𝕜 := S₀.biUnion fun c : 𝕜 ↦ coeffs.biUnion fun a : ℤ ↦
    coeffs.image fun b : ℤ ↦ c + (a : 𝕜) + (b : 𝕜) * κ
  have hcoeff_mem : ∀ z : ℤ, z.natAbs ≤ n + m → z ∈ coeffs := by
    intro z hz
    have hlt : z.natAbs ∈ Finset.range (n + m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hz)
    cases Int.natAbs_eq z with
    | inl hpos =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z.natAbs, hlt, hpos.symm⟩)
    | inr hneg =>
      have hneg' : -(z.natAbs : ℤ) = z := by omega
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.natAbs, hlt, hneg'⟩)
  have hsub : orbitSet (svTIsoAction 𝕜 n m κ) Λ ⊆
      (Set.univ.pi (fun _ : Fin n ↦ (B : Set 𝕜))) ×ˢ
        (Set.univ.pi (fun _ : Fin m ↦ (B : Set 𝕜))) := by
    intro Λ' hΛ'
    have hc : ∀ v, svBoundaryCount κ Λ' v = svBoundaryCount κ Λ v :=
      svBoundaryCount_orbit κ hΛ'
    have hnot : ∀ v₀ ∈ Finset.univ.image (svEdgeSrc κ Λ') ∪ Finset.univ.image (svEdgeTgt Λ'),
        v₀ ∈ B := by
      intro v₀ hv₀
      by_contra hv₀B
      apply hns
      refine isNegativeSpecial_of_not_in_box hκ Λ Λ' hc v₀ hv₀ ?_
      intro c hcne a b ha hb heq
      apply hv₀B
      have hcS₀ : c ∈ S₀ := by
        refine Finset.mem_filter.mpr ⟨?_, hcne⟩
        by_contra hcV₀
        have hc1 : c ∉ Finset.univ.image (svEdgeSrc κ Λ) :=
          fun h ↦ hcV₀ (Finset.mem_union_left _ h)
        have hc2 : c ∉ Finset.univ.image (svEdgeTgt Λ) :=
          fun h ↦ hcV₀ (Finset.mem_union_right _ h)
        exact hcne (svBoundaryCount_eq_zero_of_not_mem κ Λ hc1 hc2)
      rw [heq]
      exact Finset.mem_biUnion.mpr ⟨c, hcS₀, Finset.mem_biUnion.mpr
        ⟨a, hcoeff_mem a ha, Finset.mem_image.mpr ⟨b, hcoeff_mem b hb, rfl⟩⟩⟩
    refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · exact hnot (Λ'.1 i) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩))
    · exact hnot (Λ'.2 j) (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨Sum.inr j, Finset.mem_univ _, rfl⟩))
  have hbox_fin : ((Set.univ.pi (fun _ : Fin n ↦ (B : Set 𝕜))) ×ˢ
      (Set.univ.pi (fun _ : Fin m ↦ (B : Set 𝕜)))).Finite :=
    (Set.Finite.pi fun _ ↦ B.finite_toSet).prod (Set.Finite.pi fun _ ↦ B.finite_toSet)
  exact hbox_fin.subset hsub

private def svBlockWalkVec (𝕜 : Type u) [Ring 𝕜] (n m p q : ℕ)
    (r c : ℕ) (shift : 𝕜) : SuperVec 𝕜 n m :=
  (fun i ↦ if i.val < q then
      if q - r ≤ i.val then (p : 𝕜) * ((q : 𝕜) - 1 - (i.val : 𝕜)) + (p : 𝕜) * (q : 𝕜) + shift
      else if i.val + 1 + r =
          q then (p : 𝕜) * ((q : 𝕜) - 1 - (i.val : 𝕜)) + (q : 𝕜) * (c : 𝕜) + shift
      else (p : 𝕜) * ((q : 𝕜) - 1 - (i.val : 𝕜)) + shift
    else 0,
   fun j ↦ if j.val < p then
      if j.val < c then (q : 𝕜) * (j.val : 𝕜) + (p : 𝕜) * ((r : 𝕜) + 1) + shift
      else (q : 𝕜) * (j.val : 𝕜) + (p : 𝕜) * (r : 𝕜) + shift
    else 0)

private theorem svBlockWalkVec_step {𝕜 : Type u} [CommRing 𝕜] {n m p q : ℕ}
    (hqn : q ≤ n) (hpm : p ≤ m) {r c : ℕ} (hr : r < q) (hc : c < p) (shift : 𝕜) :
    let i₀ : Fin n := ⟨q - 1 - r, by omega⟩
    let j₀ : Fin m := ⟨c, by omega⟩
    svBlockWalkVec 𝕜 n m p q r c shift ∈
        svScaledHyperplane 𝕜 n m (p : 𝕜) (q : 𝕜) (IsoRoot.pos i₀ j₀) ∧
      svScaledStep (p : 𝕜) (q : 𝕜) (IsoRoot.pos i₀ j₀) (svBlockWalkVec 𝕜 n m p q r c shift) =
        svBlockWalkVec 𝕜 n m p q r (c + 1) shift := by
  intro i₀ j₀
  have hi₀_lt : i₀.val < q := by simp only [i₀]; omega
  have hj₀_lt : j₀.val < p := by simp only [j₀]; omega
  have hi₀_nle : ¬ (q - r ≤ i₀.val) := by simp only [i₀]; omega
  have hi₀_eq : i₀.val + 1 + r = q := by simp only [i₀]; omega
  have hj₀_nlt : ¬ (j₀.val < c) := by simp only [j₀]; omega
  have hcast_i₀ : (q : 𝕜) - 1 - (i₀.val : 𝕜) = (r : 𝕜) := by
    have hnat : i₀.val + 1 + r = q := hi₀_eq
    have hnat' : ((i₀.val + 1 + r : ℕ) : 𝕜) = (q : 𝕜) := congrArg Nat.cast hnat
    push_cast at hnat'
    linear_combination -hnat'
  refine ⟨?_, ?_⟩
  · simp only [svScaledHyperplane_def, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq,
      superForm_root_eq, svBlockWalkVec, hi₀_lt, hi₀_nle, hi₀_eq, hj₀_lt, hj₀_nlt, hcast_i₀]
    ring
  · ext k
    · simp only [svScaledStep_def, svScaledRootVec_def, IsoRoot.pos_def, ↓reduceIte, Prod.fst_add,
        Pi.add_apply, svBlockWalkVec, Pi.single_apply]
      by_cases hk : k = i₀
      · subst hk
        simp only [hi₀_lt, hi₀_nle, hi₀_eq, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · by_cases hkq : k.val < q
        · have hk_ne : k.val + 1 + r ≠ q := fun h ↦ hk (Fin.ext (by simp only [i₀]; omega))
          simp [hk, hkq, hk_ne]
        · simp [hk, hkq]
    · simp only [svScaledStep_def, svScaledRootVec_def, IsoRoot.pos_def, ↓reduceIte, Prod.snd_add,
        Pi.add_apply, svBlockWalkVec, Pi.single_apply]
      by_cases hk : k = j₀
      · subst hk
        have hj_lt_succ : j₀.val < c + 1 := by simp only [j₀]; omega
        simp only [hj₀_lt, hj₀_nlt, ↓reduceIte, hj_lt_succ]
        ring
      · have hk_val : k.val ≠ c := fun h ↦ hk (Fin.ext (by simpa [j₀] using h))
        have hlt_iff : k.val < c + 1 ↔ k.val < c := by omega
        by_cases hkp : k.val < p <;> simp [hk, hkp, hlt_iff]

private theorem svBlockWalkVec_col_end {𝕜 : Type u} [CommRing 𝕜] (n m p q r : ℕ)
    (hr : r < q) (shift : 𝕜) :
    svBlockWalkVec 𝕜 n m p q r p shift = svBlockWalkVec 𝕜 n m p q (r + 1) 0 shift := by
  ext k
  · simp only [svBlockWalkVec, Nat.cast_zero, mul_zero, add_zero]
    split_ifs <;> first | omega | ring
  · simp only [svBlockWalkVec, Nat.cast_add, Nat.cast_one]
    split_ifs <;> first | omega | ring

private theorem svBlockWalkVec_row_end {𝕜 : Type u} [CommRing 𝕜] (n m p q : ℕ) (shift : 𝕜) :
    svBlockWalkVec 𝕜 n m p q q 0 shift =
      svBlockWalkVec 𝕜 n m p q 0 0 (shift + (p : 𝕜) * (q : 𝕜)) := by
  ext k
  · simp only [svBlockWalkVec, Nat.cast_zero, mul_zero, add_zero]
    split_ifs <;> first | omega | ring
  · simp only [svBlockWalkVec, Nat.cast_zero, mul_zero, add_zero]
    split_ifs <;> first | omega | ring

private theorem svBlockWalkVec_orbit_next {𝕜 : Type u} [CommRing 𝕜] {n m p q : ℕ}
    (hqn : q ≤ n) (hpm : p ≤ m) (shift : 𝕜) :
    OrbitRel (svScaledAction 𝕜 n m (p : 𝕜) (q : 𝕜))
      (svBlockWalkVec 𝕜 n m p q 0 0 shift)
      (svBlockWalkVec 𝕜 n m p q 0 0 (shift + (p : 𝕜) * (q : 𝕜))) := by
  have hcol : ∀ (r : ℕ) (hr : r < q) (c : ℕ) (hc : c ≤ p),
      OrbitRel (svScaledAction 𝕜 n m (p : 𝕜) (q : 𝕜))
        (svBlockWalkVec 𝕜 n m p q r 0 shift)
        (svBlockWalkVec 𝕜 n m p q r c shift) := by
    intro r hr c hc
    induction c with
    | zero => exact orbitRel_refl _ _
    | succ c ih =>
      have hc' : c < p := hc
      obtain ⟨hmem, hstep⟩ := svBlockWalkVec_step hqn hpm hr hc' shift
      let i₀ : Fin n := ⟨q - 1 - r, by omega⟩
      let j₀ : Fin m := ⟨c, by omega⟩
      refine orbitRel_trans _ (ih (Nat.le_of_lt hc')) ?_
      rw [orbitRel_def]
      refine Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
        ⟨IsoRoot.pos i₀ j₀, (IsoRoot.pos i₀ j₀).negate, rhoMor (IsoRoot.pos i₀ j₀),
          by rw [svScaledAction_obj]; dsimp only [i₀, j₀]; exact hmem, ?_⟩)
      rw [svScaledAction_map_apply, rhoMor_val]
      simp only [↓reduceIte]
      dsimp only [i₀, j₀]
      exact hstep
  have hrow : ∀ r : ℕ, r ≤ q →
      OrbitRel (svScaledAction 𝕜 n m (p : 𝕜) (q : 𝕜))
        (svBlockWalkVec 𝕜 n m p q 0 0 shift)
        (svBlockWalkVec 𝕜 n m p q r 0 shift) := by
    intro r hr
    induction r with
    | zero => exact orbitRel_refl _ _
    | succ r ih =>
      have hr' : r < q := hr
      refine orbitRel_trans _ (ih (Nat.le_of_lt hr')) ?_
      rw [← svBlockWalkVec_col_end n m p q r hr' shift]
      exact hcol r hr' p (le_refl p)
  rw [← svBlockWalkVec_row_end n m p q shift]
  exact hrow q (le_refl q)

private theorem exists_infinite_orbit_of_isNegativeSpecial
    {𝕜 : Type u} [Field 𝕜] [CharZero 𝕜] {n m : ℕ} {κ : 𝕜}
    (hspec : IsNegativeSpecial 𝕜 n m κ) :
    ∃ Λ : SuperVec 𝕜 n m, ¬ (orbitSet (svTIsoAction 𝕜 n m κ) Λ).Finite := by
  rcases hspec with ⟨p, q, hp1, hpm, hq1, hqn, _, hmul⟩
  have hq0 : (q : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ_eq : κ = -((p : 𝕜) / (q : 𝕜)) := by
    have hmul' : (q : 𝕜) * κ = -(p : 𝕜) := hmul
    field_simp [hq0]
    linear_combination hmul'
  rw [hκ_eq]
  let Λ_sc : SuperVec 𝕜 n m := svBlockWalkVec 𝕜 n m p q 0 0 0
  let Λ : SuperVec 𝕜 n m := (superVecScaleEquiv 𝕜 hq0).symm Λ_sc
  refine ⟨Λ, fun hfin ↦ ?_⟩
  have heq := isEquivariantBijection_svTIso_svScaled 𝕜 n m (p : 𝕜) hq0
  have himg : superVecScaleEquiv 𝕜 hq0 '' orbitSet (svTIsoAction 𝕜 n m (-((p : 𝕜) / (q : 𝕜)))) Λ =
      orbitSet (svScaledAction 𝕜 n m (p : 𝕜) (q : 𝕜)) Λ_sc := by
    simpa [Λ] using heq.orbitSet_image Λ
  have hfin_sc : (orbitSet (svScaledAction 𝕜 n m (p : 𝕜) (q : 𝕜)) Λ_sc).Finite :=
    himg ▸ hfin.image _
  let seq : ℕ → SuperVec 𝕜 n m :=
    fun k ↦ svBlockWalkVec 𝕜 n m p q 0 0 ((k : 𝕜) * ((p : 𝕜) * (q : 𝕜)))
  have hseq_mem : ∀ k : ℕ, seq k ∈ orbitSet (svScaledAction 𝕜 n m (p : 𝕜) (q : 𝕜)) Λ_sc := by
    intro k
    induction k with
    | zero =>
      simp only [seq, Nat.cast_zero, zero_mul]
      exact mem_orbitSet_self _ _
    | succ k ih =>
      have hnext := svBlockWalkVec_orbit_next (𝕜 := 𝕜) hqn hpm ((k : 𝕜) * ((p : 𝕜) * (q : 𝕜)))
      have hadd : ((k + 1 : ℕ) : 𝕜) * ((p : 𝕜) * (q : 𝕜)) =
          (k : 𝕜) * ((p : 𝕜) * (q : 𝕜)) + (p : 𝕜) * (q : 𝕜) := by
        push_cast
        ring
      rw [mem_orbitSet_iff] at ih ⊢
      dsimp only [seq]
      rw [hadd]
      exact orbitRel_trans _ ih hnext
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    let i₀ : Fin n := ⟨0, by omega⟩
    have h0 := congrArg (fun v : SuperVec 𝕜 n m ↦ v.1 i₀) hab
    have hq_pos : i₀.val < q := by simp only [i₀]; omega
    have hq_nle : ¬ (q - 0 ≤ i₀.val) := by simp only [i₀]; omega
    have h1 : (seq a).1 i₀ - (seq b).1 i₀ = 0 := sub_eq_zero.mpr h0
    simp only [seq, svBlockWalkVec, hq_pos, hq_nle, ↓reduceIte] at h1
    have hdiff : ((a : 𝕜) - (b : 𝕜)) * ((p : 𝕜) * (q : 𝕜)) = 0 := by
      split_ifs at h1 <;> linear_combination h1
    have hpq0 : (p : 𝕜) * (q : 𝕜) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq0
    have hab_cast : (a : 𝕜) = (b : 𝕜) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpq0)
    exact Nat.cast_injective hab_cast
  exact (Set.infinite_of_injective_forall_mem hseq_inj hseq_mem) hfin_sc

end SergeevVeselovProof

section SergeevVeselovFiniteness

universe u

/-- **Sergeev–Veselov finiteness theorem (characteristic-zero form)**: over any field
$\mathbb{k}$ of characteristic zero and for a nonzero parameter $\kappa \in \mathbb{k}$, every
$\mathfrak{W}$-orbit of `svWeylAction 𝕜 n m κ` on $\mathbb{k}^{n|m}$ is finite if and only if
$\kappa$ is not negative special for $(n, m)$. -/
theorem svWeylAction_all_orbits_finite_iff
    (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] (n m : ℕ) {κ : 𝕜} (hκ : κ ≠ 0) :
    (∀ Λ : SuperVec 𝕜 n m, (orbitSet (svWeylAction 𝕜 n m κ) Λ).Finite) ↔
      ¬ IsNegativeSpecial 𝕜 n m κ := by
  constructor
  · intro hfin hspec
    obtain ⟨Λ, hinf⟩ := exists_infinite_orbit_of_isNegativeSpecial hspec
    exact hinf ((svWeylAction_orbit_finite_iff 𝕜 κ Λ).mp (hfin Λ))
  · intro hns Λ
    exact (svWeylAction_orbit_finite_iff 𝕜 κ Λ).mpr
      (svTIsoAction_all_orbits_finite_of_not_isNegativeSpecial hκ hns Λ)

/-- **Sergeev–Veselov finiteness theorem**: over an algebraically closed field $\mathbb{k}$ of
characteristic zero and for a nonzero parameter $\kappa \in \mathbb{k}$, every
$\mathfrak{W}$-orbit of `svWeylAction 𝕜 n m κ` on $\mathbb{k}^{n|m}$ is finite if and only if
$\kappa$ is not negative special for $(n, m)$.

Reference: Sergeev, A. N.; Veselov, A. P. (2017), "Orbits and invariants of super Weyl groupoid",
*Int. Math. Res. Not. IMRN*, no. 20, 6149–6167, MR3712194, doi:10.1093/imrn/rnw182,
Theorem 1.1. -/
@[nolint unusedArguments]
theorem sergeevVeselov_all_orbits_finite_iff
    (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] (n m : ℕ) {κ : 𝕜} (hκ : κ ≠ 0) :
    (∀ Λ : SuperVec 𝕜 n m, (orbitSet (svWeylAction 𝕜 n m κ) Λ).Finite) ↔
      ¬ IsNegativeSpecial 𝕜 n m κ :=
  svWeylAction_all_orbits_finite_iff 𝕜 n m hκ

/-- Isotropic-subgroupoid form of the Sergeev–Veselov finiteness theorem: all
$\mathfrak{T}_{\mathrm{iso}}$-orbits of `svTIsoAction 𝕜 n m κ` on $\mathbb{k}^{n|m}$ are
finite if and only if $\kappa$ is not negative special for $(n, m)$. -/
theorem svTIsoAction_all_orbits_finite_iff
    (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] (n m : ℕ) {κ : 𝕜} (hκ : κ ≠ 0) :
    (∀ Λ : SuperVec 𝕜 n m, (orbitSet (svTIsoAction 𝕜 n m κ) Λ).Finite) ↔
      ¬ IsNegativeSpecial 𝕜 n m κ := by
  rw [← sergeevVeselov_all_orbits_finite_iff 𝕜 n m hκ]
  exact forall_congr' fun Λ ↦ (svWeylAction_orbit_finite_iff 𝕜 κ Λ).symm

/-- Scaled $\mathfrak{W}$-action form of the Sergeev–Veselov finiteness theorem for nonzero
parameters $p, q \in \mathbb{k}$. -/
theorem svScaledWeylAction_all_orbits_finite_iff
    (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] (n m : ℕ)
    {p q : 𝕜} (hp : p ≠ 0) (hq : q ≠ 0) :
    (∀ Λ : SuperVec 𝕜 n m, (orbitSet (svScaledWeylAction 𝕜 n m p q) Λ).Finite) ↔
      ¬ IsNegativeSpecial 𝕜 n m (-(p / q)) := by
  have hκ : -(p / q) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hp hq)
  rw [← sergeevVeselov_all_orbits_finite_iff 𝕜 n m hκ]
  constructor
  · intro h Λ
    have heq := isEquivariantBijection_svTIsoWeyl_svScaledWeyl 𝕜 n m p hq
    have himg : superVecScaleEquiv 𝕜 hq '' orbitSet (svWeylAction 𝕜 n m (-(p / q))) Λ =
        orbitSet (svScaledWeylAction 𝕜 n m p q) (superVecScaleEquiv 𝕜 hq Λ) :=
      heq.orbitSet_image Λ
    exact Set.Finite.of_finite_image (himg ▸ h _)
      (superVecScaleEquiv 𝕜 hq).injective.injOn
  · intro h Λ
    have heq := isEquivariantBijection_svTIsoWeyl_svScaledWeyl 𝕜 n m p hq
    let Λ₀ := (superVecScaleEquiv 𝕜 hq).symm Λ
    have himg : superVecScaleEquiv 𝕜 hq '' orbitSet (svWeylAction 𝕜 n m (-(p / q))) Λ₀ =
        orbitSet (svScaledWeylAction 𝕜 n m p q) Λ := by
      simpa [Λ₀] using heq.orbitSet_image Λ₀
    exact himg ▸ (h Λ₀).image _

/-- Scaled $\mathfrak{T}_{\mathrm{iso}}$-action form of the Sergeev–Veselov finiteness theorem
for nonzero parameters $p, q \in \mathbb{k}$. -/
theorem svScaledAction_all_orbits_finite_iff
    (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] (n m : ℕ)
    {p q : 𝕜} (hp : p ≠ 0) (hq : q ≠ 0) :
    (∀ Λ : SuperVec 𝕜 n m, (orbitSet (svScaledAction 𝕜 n m p q) Λ).Finite) ↔
      ¬ IsNegativeSpecial 𝕜 n m (-(p / q)) := by
  rw [← svScaledWeylAction_all_orbits_finite_iff 𝕜 n m hp hq]
  exact forall_congr' fun Λ ↦ (svScaledWeylAction_orbit_finite_iff 𝕜 p q Λ).symm

/-- Natural-number parameter specialization of `svScaledAction_all_orbits_finite_iff` for coprime
positive integers $p, q$: all orbits of $SV^{p, q}$ on $\mathbb{k}^{n|m}$ are finite if and only
if $\neg (p \le m \wedge q \le n)$. -/
theorem svScaledAction_nat_all_orbits_finite_iff
    (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] (n m : ℕ)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (∀ Λ : SuperVec 𝕜 n m, (orbitSet (svScaledAction 𝕜 n m (p : 𝕜) (q : 𝕜)) Λ).Finite) ↔
      ¬ (p ≤ m ∧ q ≤ n) := by
  have hp0 : (p : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq0 : (q : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [svScaledAction_all_orbits_finite_iff 𝕜 n m hp0 hq0,
    isNegativeSpecial_neg_div_iff 𝕜 n m hp hq hcop]

end SergeevVeselovFiniteness

section InfiniteOrbitConjecture

universe u

/-- Open conjecture on infinite orbits of the Weyl groupoid action on $\mathbb{k}^{n|m}$ at
parameter $\kappa = -m/n$ (rescaled to $(p, q) = (m, n)$): over an algebraically closed field
$\mathbb{k}$ of characteristic zero and for coprime positive integers $n, m$, every infinite
$\mathfrak{W}$-orbit for `svScaledWeylAction 𝕜 n m m n` contains a constant translate
`baseLambda0SuperVec 𝕜 n m + constSuperVec c` of $\Lambda_0$.

Conjecture formulated by I. M. Musson (2024). -/
def InfiniteOrbitConjecture (𝕜 : Type u) [Field 𝕜] (n m : ℕ) : Prop :=
  ∀ [CharZero 𝕜] [IsAlgClosed 𝕜], 0 < n → 0 < m → Nat.Coprime n m →
    ∀ Λ : SuperVec 𝕜 n m,
      ¬ (orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) Λ).Finite →
        ∃ c : 𝕜,
          baseLambda0SuperVec 𝕜 n m + constSuperVec c ∈
            orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) Λ

/-- Definitional unfolding of `InfiniteOrbitConjecture`. -/
theorem infiniteOrbitConjecture_def (𝕜 : Type u) [Field 𝕜] (n m : ℕ) :
    InfiniteOrbitConjecture 𝕜 n m ↔
      (∀ [CharZero 𝕜] [IsAlgClosed 𝕜], 0 < n → 0 < m → Nat.Coprime n m →
        ∀ Λ : SuperVec 𝕜 n m,
          ¬ (orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) Λ).Finite →
            ∃ c : 𝕜,
              baseLambda0SuperVec 𝕜 n m + constSuperVec c ∈
                orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) Λ) :=
  Iff.rfl

/-- Inside a $\mathfrak{W}$-orbit of `svScaledWeylAction 𝕜 n m p q`, allowing an explicit even Weyl
group factor `weylActVec w` on `baseLambda0SuperVec 𝕜 n m` yields an equivalent condition. -/
theorem infiniteOrbitConjecture_iff_exists_weylShift
    (𝕜 : Type u) [Field 𝕜] (n m : ℕ) :
    InfiniteOrbitConjecture 𝕜 n m ↔
      (∀ [CharZero 𝕜] [IsAlgClosed 𝕜], 0 < n → 0 < m → Nat.Coprime n m →
        ∀ Λ : SuperVec 𝕜 n m,
          ¬ (orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) Λ).Finite →
            ∃ (c : 𝕜) (w : WeylGroup n m),
              weylActVec w (baseLambda0SuperVec 𝕜 n m) + constSuperVec c ∈
                orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) Λ) := by
  constructor
  · intro h _ _ hn hm hcop Λ hinf
    obtain ⟨c, hc⟩ := h hn hm hcop Λ hinf
    exact ⟨c, 1, by simpa using hc⟩
  · intro h _ _ hn hm hcop Λ hinf
    obtain ⟨c, w, hc⟩ := h hn hm hcop Λ hinf
    refine ⟨c, ?_⟩
    have hw : OrbitRel (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜))
        (weylActVec w (baseLambda0SuperVec 𝕜 n m) + constSuperVec c)
        (weylActVec w⁻¹ (weylActVec w (baseLambda0SuperVec 𝕜 n m) + constSuperVec c)) := by
      rw [orbitRel_def]
      exact Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
        ⟨Sum.inl (), Sum.inl (),
          ((w⁻¹ : WeylGroup n m) : (Sum.inl () : WeylGroupoidObj n m) ⟶ Sum.inl ()),
          by rw [svScaledWeylAction_obj_inl]; exact Set.mem_univ _, by simp⟩)
    have hnorm : weylActVec w⁻¹ (weylActVec w (baseLambda0SuperVec 𝕜 n m) + constSuperVec c) =
        baseLambda0SuperVec 𝕜 n m + constSuperVec c := by
      rw [weylActVec_add, ← weylActVec_mul, inv_mul_cancel, weylActVec_one, weylActVec_const]
    rw [hnorm] at hw
    exact (mem_orbitSet_iff _ _ _).mpr (orbitRel_trans _ ((mem_orbitSet_iff _ _ _).mp hc) hw)

end InfiniteOrbitConjecture

section UnconditionalCasesAndSharpness

universe u

private theorem svWeylAction_orbit_subset_weyl_of_isoEmpty {𝕜 : Type u} [Ring 𝕜] {n m : ℕ}
    (hempty : IsEmpty (IsoRoot n m)) (κ : 𝕜) (Λ : SuperVec 𝕜 n m) :
    orbitSet (svWeylAction 𝕜 n m κ) Λ ⊆ Set.range (fun w : WeylGroup n m ↦ weylActVec w Λ) := by
  intro v hv
  rw [mem_orbitSet_iff, orbitRel_def] at hv
  induction hv with
  | refl => exact ⟨1, weylActVec_one Λ⟩
  | @tail u v _ huv ih =>
    rcases ih with ⟨w₀, rfl⟩
    rw [cayleyDigraph_adj] at huv
    rcases huv with ⟨X, Y, f, _, huv⟩
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s
    · let w : WeylGroup n m := f
      refine ⟨w * w₀, ?_⟩
      dsimp only
      rw [← huv, svWeylAction_map_inl_apply, weylActVec_mul]
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact hempty.elim r

/-- Unconditional boundary case ($n = 0$): all orbits of `svWeylAction 𝕜 0 m κ` are finite
over any ring `𝕜`, matching `¬ IsNegativeSpecial 𝕜 0 m κ`. -/
theorem svWeylAction_all_orbits_finite_of_zero_left (𝕜 : Type u) [Ring 𝕜] (m : ℕ) (κ : 𝕜) :
    ∀ Λ : SuperVec 𝕜 0 m, (orbitSet (svWeylAction 𝕜 0 m κ) Λ).Finite := by
  intro Λ
  have hempty : IsEmpty (IsoRoot 0 m) := ⟨fun r ↦ Fin.elim0 r.row⟩
  exact (Set.finite_range _).subset (svWeylAction_orbit_subset_weyl_of_isoEmpty hempty κ Λ)

/-- Unconditional boundary case ($m = 0$): all orbits of `svWeylAction 𝕜 n 0 κ` are finite
over any ring `𝕜`, matching `¬ IsNegativeSpecial 𝕜 n 0 κ`. -/
theorem svWeylAction_all_orbits_finite_of_zero_right (𝕜 : Type u) [Ring 𝕜] (n : ℕ) (κ : 𝕜) :
    ∀ Λ : SuperVec 𝕜 n 0, (orbitSet (svWeylAction 𝕜 n 0 κ) Λ).Finite := by
  intro Λ
  have hempty : IsEmpty (IsoRoot n 0) := ⟨fun r ↦ Fin.elim0 r.col⟩
  exact (Set.finite_range _).subset (svWeylAction_orbit_subset_weyl_of_isoEmpty hempty κ Λ)

/-- Unconditional nontrivial base case ($(n, m) = (1, 1)$ with $\kappa \neq -1$): over any ring
`𝕜`, every orbit of `svWeylAction 𝕜 1 1 κ` has at most two elements and is therefore finite,
matching `¬ IsNegativeSpecial 𝕜 1 1 κ`. -/
theorem svWeylAction_one_one_all_orbits_finite (𝕜 : Type u) [Ring 𝕜] {κ : 𝕜} (hκ : κ ≠ -1) :
    ∀ Λ : SuperVec 𝕜 1 1, (orbitSet (svWeylAction 𝕜 1 1 κ) Λ).Finite := by
  intro Λ
  rw [svWeylAction_orbit_finite_iff]
  classical
  have h1κ : 1 + κ ≠ 0 := fun h ↦ hκ (eq_neg_of_add_eq_zero_right h)
  let p0 : IsoRoot 1 1 := IsoRoot.pos 0 0
  let n0 : IsoRoot 1 1 := IsoRoot.neg 0 0
  have hroot_eq : ∀ r : IsoRoot 1 1, r = p0 ∨ r = n0 := by
    rintro ⟨b, i, j⟩
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    cases b
    · exact Or.inr (IsoRoot.neg_def 0 0).symm
    · exact Or.inl (IsoRoot.pos_def 0 0).symm
  let S : Set (SuperVec 𝕜 1 1) :=
    if Λ.1 0 - Λ.2 0 = 0 then {Λ, svTIsoStep κ p0 Λ}
    else if Λ.1 0 - Λ.2 0 = 1 + κ then {Λ, svTIsoStep κ n0 Λ}
    else {Λ}
  have hS_fin : S.Finite := by
    dsimp only [S]
    split_ifs <;> simp
  have hsub : orbitSet (svTIsoAction 𝕜 1 1 κ) Λ ⊆ S := by
    intro v hv
    rw [mem_orbitSet_iff, orbitRel_def] at hv
    induction hv with
    | refl =>
      dsimp only [S]
      split_ifs <;> simp
    | @tail u v _ huv ih =>
      rw [cayleyDigraph_adj] at huv
      rcases huv with ⟨r, s, f, hu, huv⟩
      rcases f with ⟨b, rfl⟩
      cases b
      · have heq : v = u := by
          simpa [svTIsoAction_map_apply] using huv.symm
        simpa [heq] using ih
      · have huv' : svTIsoStep κ r u = v := by
          simpa [svTIsoAction_map_apply] using huv
        subst huv'
        rw [svTIsoAction_obj] at hu
        have hu_diff : u.1 0 - u.2 0 = if r.isPos then 0 else 1 + κ := by
          simpa [svTIsoHyperplane_def, superForm_root_eq,
            Fin.eq_zero r.row, Fin.eq_zero r.col] using hu
        have hstep_pos : u.1 0 - u.2 0 = 0 → r = p0 := by
          intro h0
          rcases hroot_eq r with rfl | rfl
          · rfl
          · simp only [n0, IsoRoot.neg_def, Bool.false_eq_true, ↓reduceIte] at hu_diff
            exact absurd (h0.symm.trans hu_diff).symm h1κ
        have hstep_neg : u.1 0 - u.2 0 = 1 + κ → r = n0 := by
          intro h1
          rcases hroot_eq r with rfl | rfl
          · simp only [p0, IsoRoot.pos_def, ↓reduceIte] at hu_diff
            exact absurd (hu_diff.symm.trans h1).symm h1κ
          · rfl
        have hpn : p0.negate = n0 := IsoRoot.negate_pos 0 0
        have hnp : n0.negate = p0 := IsoRoot.negate_neg 0 0
        dsimp only [S] at ih ⊢
        by_cases hΛ0 : Λ.1 0 - Λ.2 0 = 0
        · simp only [hΛ0, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
          rcases ih with rfl | rfl
          · rw [hstep_pos hΛ0]
            exact Or.inr rfl
          · have hdiff : (svTIsoStep κ p0 Λ).1 0 - (svTIsoStep κ p0 Λ).2 0 = 1 + κ := by
              have hmem := svTIsoStep_mem (κ := κ) (r := p0)
                (by simpa [svTIsoHyperplane_def, p0, IsoRoot.pos_def,
                  superForm_root_eq] using hΛ0)
              simpa [svTIsoHyperplane_def, p0, IsoRoot.pos_def,
                IsoRoot.negate_def, superForm_root_eq] using hmem
            rw [hstep_neg hdiff, ← hpn, svTIsoStep_negate_self]
            exact Or.inl rfl
        · by_cases hΛ1 : Λ.1 0 - Λ.2 0 = 1 + κ
          · simp only [hΛ0, ↓reduceIte] at ih ⊢
            simp only [hΛ1, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
            rcases ih with rfl | rfl
            · rw [hstep_neg hΛ1]
              exact Or.inr rfl
            · have hdiff : (svTIsoStep κ n0 Λ).1 0 - (svTIsoStep κ n0 Λ).2 0 = 0 := by
                have hmem := svTIsoStep_mem (κ := κ) (r := n0)
                  (by simpa [svTIsoHyperplane_def, n0, IsoRoot.neg_def,
                    superForm_root_eq] using hΛ1)
                simpa [svTIsoHyperplane_def, n0, IsoRoot.neg_def,
                  IsoRoot.negate_def, superForm_root_eq] using hmem
              rw [hstep_pos hdiff, ← hnp, svTIsoStep_negate_self]
              exact Or.inl rfl
          · simp only [hΛ0, ↓reduceIte] at ih
            simp only [hΛ1, ↓reduceIte, Set.mem_singleton_iff] at ih
            subst ih
            rcases hroot_eq r with rfl | rfl
            · simp only [p0, IsoRoot.pos_def, ↓reduceIte] at hu_diff
              exact absurd hu_diff hΛ0
            · simp only [n0, IsoRoot.neg_def, Bool.false_eq_true, ↓reduceIte] at hu_diff
              exact absurd hu_diff hΛ1
  exact hS_fin.subset hsub

/-- Negative-special infinite-orbit witness: over any characteristic-zero ring `𝕜`, for
$(n, m) = (1, 1)$ and $\kappa = -1$, `IsNegativeSpecial 𝕜 1 1 (-1)` holds and the orbit of $0$
under `svWeylAction 𝕜 1 1 (-1)` is infinite. -/
theorem not_svWeylAction_all_orbits_finite_one_one_neg_one (𝕜 : Type u) [Ring 𝕜] [CharZero 𝕜] :
    IsNegativeSpecial 𝕜 1 1 (-1) ∧
      ¬ (∀ Λ : SuperVec 𝕜 1 1, (orbitSet (svWeylAction 𝕜 1 1 (-1)) Λ).Finite) := by
  refine ⟨(isNegativeSpecial_one_one_iff 𝕜 (-1)).mpr rfl, ?_⟩
  intro hfin
  have hfin_iso : (orbitSet (svTIsoAction 𝕜 1 1 (-1)) (0 : SuperVec 𝕜 1 1)).Finite :=
    (svWeylAction_orbit_finite_iff 𝕜 (-1) (0 : SuperVec 𝕜 1 1)).mp (hfin 0)
  let seq : ℕ → SuperVec 𝕜 1 1 := fun k ↦ (fun _ ↦ (k : 𝕜), fun _ ↦ (k : 𝕜))
  have hseq_mem : ∀ k : ℕ, seq k ∈ orbitSet (svTIsoAction 𝕜 1 1 (-1)) 0 := by
    intro k
    induction k with
    | zero =>
      have h0 : seq 0 = 0 := by ext i <;> simp [seq]
      rw [h0]
      exact mem_orbitSet_self _ _
    | succ k ih =>
      have hhyp : seq k ∈ svTIsoHyperplane 𝕜 1 1 (-1) (IsoRoot.pos 0 0) := by
        simp [svTIsoHyperplane_def, seq, IsoRoot.pos_def]
      have hstep : svTIsoStep (-1) (IsoRoot.pos 0 0) (seq k) = seq (k + 1) := by
        ext i <;> simp [svTIsoStep_def, svTIsoRootVec_def, seq, IsoRoot.pos_def, Fin.eq_zero i]
      rw [mem_orbitSet_iff]
      refine orbitRel_trans _ ((mem_orbitSet_iff _ _ _).mp ih) ?_
      rw [orbitRel_def]
      exact Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
        ⟨IsoRoot.pos 0 0, (IsoRoot.pos 0 0).negate, rhoMor (IsoRoot.pos 0 0),
          by rw [svTIsoAction_obj]; exact hhyp,
          by simp [svTIsoAction_map_apply, hstep]⟩)
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    have h0 : (seq a).1 0 = (seq b).1 0 := congrArg (fun x ↦ x.1 0) hab
    exact Nat.cast_injective h0
  exact (Set.infinite_of_injective_forall_mem hseq_inj hseq_mem) hfin_iso

/-- Characteristic-zero sharpness counterexample: over the algebraically closed characteristic-$2$
field $\mathbb{k} = \overline{\mathbb{F}_2}$ (`AlgebraicClosure (ZMod 2)`), the nonzero
parameter $\kappa = -1 \neq 0$ is negative special for $(n, m) = (1, 1)$, yet every orbit of
`svWeylAction 𝕜 1 1 (-1)` is finite (of cardinality at most $2$). This shows `[CharZero 𝕜]`
cannot be dropped from `sergeevVeselov_all_orbits_finite_iff`. -/
theorem svWeylAction_all_orbits_finite_char_two :
    ∃ (𝕜 : Type) (_ : Field 𝕜) (_ : IsAlgClosed 𝕜) (_ : CharP 𝕜 2),
      (-1 : 𝕜) ≠ 0 ∧ IsNegativeSpecial 𝕜 1 1 (-1) ∧
        ∀ Λ : SuperVec 𝕜 1 1, (orbitSet (svWeylAction 𝕜 1 1 (-1)) Λ).Finite := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨AlgebraicClosure (ZMod 2), inferInstance, inferInstance, inferInstance, ?_⟩
  let 𝕜 := AlgebraicClosure (ZMod 2)
  have h2 : (2 : 𝕜) = 0 := by
    have hz : ((2 : ℕ) : 𝕜) = 0 := CharP.cast_eq_zero 𝕜 2
    simpa using hz
  have h1_add_1 : (1 : 𝕜) + 1 = 0 := by
    calc
      (1 : 𝕜) + 1 = (2 : 𝕜) := by norm_num
      _ = 0 := h2
  have hneg1 : (-1 : 𝕜) = 1 := neg_eq_iff_add_eq_zero.mpr h1_add_1
  refine ⟨by rw [hneg1]; exact one_ne_zero, (isNegativeSpecial_one_one_iff 𝕜 (-1)).mpr rfl, ?_⟩
  intro Λ
  rw [svWeylAction_orbit_finite_iff]
  let delta : SuperVec 𝕜 1 1 := (fun _ ↦ 1, fun _ ↦ 1)
  have hsub : orbitSet (svTIsoAction 𝕜 1 1 (-1)) Λ ⊆ {Λ, Λ + delta} := by
    intro v hv
    rw [mem_orbitSet_iff, orbitRel_def] at hv
    induction hv with
    | refl => exact Set.mem_insert _ _
    | @tail u v _ huv ih =>
      rw [cayleyDigraph_adj] at huv
      rcases huv with ⟨r, s, f, _, huv⟩
      rcases f with ⟨b, rfl⟩
      cases b
      · have heq : v = u := by
          simpa [svTIsoAction_map_apply] using huv.symm
        simpa [heq] using ih
      · have huv' : svTIsoStep (-1 : 𝕜) r u = v := by
          simpa [svTIsoAction_map_apply] using huv
        have hstep_delta : svTIsoStep (-1 : 𝕜) r u = u + delta := by
          rcases r with ⟨isPos, i, j⟩
          have hi : i = 0 := Fin.ext (by omega)
          have hj : j = 0 := Fin.ext (by omega)
          subst hi hj
          cases isPos <;> ext idx <;>
            simp [svTIsoStep_def, svTIsoRootVec_def, delta, Fin.eq_zero idx, hneg1, sub_eq_add_neg]
        rw [← huv', hstep_delta]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
        rcases ih with rfl | rfl
        · exact Or.inr rfl
        · left
          ext idx <;> simp [delta, add_assoc, h1_add_1]
  exact ((Set.finite_singleton (Λ + delta)).insert Λ).subset hsub

end UnconditionalCasesAndSharpness

end LieSuperalgebra
