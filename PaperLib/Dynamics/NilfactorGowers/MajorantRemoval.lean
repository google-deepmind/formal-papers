module

public import PaperLib.Dynamics.NilfactorGowers.HypergraphTransference

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CFZ Majorant Removal and Linear-Form Parametrization on `ZMod N`

This module establishes the hypergraph parametrization of `zmodAPCountGF k`, the cube linear-form
correlation bound under `HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν`, and the
fixed-complexity Conlon–Fox–Zhao majorant removal lemma (`cfz_majorant_removal`).

## Main declarations

* `Dynamics.apForm`, `Dynamics.dropEquiv`, `Dynamics.splitCoordEquiv`, `Dynamics.avgCoord`:
  arithmetic-progression linear forms and coordinate-averaging helpers on `Fin k → ZMod N`.
* `Dynamics.zmodAPCountGF_eq_hypergraph`: exact hypergraph parametrization of `zmodAPCountGF k f`.
* `Dynamics.abs_cube_prod_mix_sub_one_le`: master correlation bound for arbitrary convex mixtures
  of `ν` and `1` along cube vertices `{(j, ω) : ω j = false}`.
* `Dynamics.cfz_majorant_removal`: fixed-complexity majorant removal bound via `k - 1` weighted
  Cauchy–Schwarz steps.
-/

@[expose] public section

namespace Dynamics

open scoped BigOperators

/-! ### Section 1: Hypergraph Parametrization of `k`-APs and Coordinate Helpers -/

/-- The `j`-th linear form `∑ i, (i - j) * x_i` on `Fin k → ZMod N`, omitting coordinate `j`. -/
def apForm {N k : ℕ} (j : Fin k) (x : Fin k → ZMod N) : ZMod N :=
  ∑ i : Fin k, (((i.val : ℤ) - (j.val : ℤ)) : ZMod N) * x i

theorem apForm_def {N k : ℕ} (j : Fin k) (x : Fin k → ZMod N) :
    apForm j x = ∑ i : Fin k, (((i.val : ℤ) - (j.val : ℤ)) : ZMod N) * x i := rfl

theorem apForm_eq_add_mul {N k : ℕ} (j : Fin k) (x : Fin k → ZMod N) :
    apForm j x =
      (∑ i : Fin k, (i.val : ZMod N) * x i) + (j.val : ZMod N) * (- ∑ i : Fin k, x i) := by
  unfold apForm
  have hterm : ∀ i : Fin k,
      (((i.val : ℤ) - (j.val : ℤ)) : ZMod N) * x i =
      (i.val : ZMod N) * x i - (j.val : ZMod N) * x i := fun i ↦ by
    push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_neg, sub_eq_add_neg]

theorem apForm_eq_of_eq_ne {N k : ℕ} (j : Fin k) {x y : Fin k → ZMod N}
    (hxy : ∀ i, i ≠ j → x i = y i) : apForm j x = apForm j y := by
  unfold apForm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = j
  · subst hi; simp
  · rw [hxy i hi]

theorem apForm_omitsCoord {N k : ℕ} (j : Fin k) (F : ZMod N → ℝ) :
    OmitsCoord j (fun x : Fin k → ZMod N ↦ F (apForm j x)) := fun _ _ hxy ↦
  congrArg F (apForm_eq_of_eq_ne j hxy)

/-- Explicit bijection `Fin (k - 1) ≃ {j : Fin k // j ≠ m}`. -/
def dropEquiv {k : ℕ} (m : Fin k) : Fin (k - 1) ≃ {j : Fin k // j ≠ m} where
  toFun t :=
    if h : t.val < m.val then
      ⟨⟨t.val, by omega⟩, by intro heq; have := congrArg Fin.val heq; simp at this; omega⟩
    else
      ⟨⟨t.val + 1, by omega⟩, by
        intro heq; have := congrArg Fin.val heq; simp at this; omega⟩
  invFun j :=
    if h : j.val.val < m.val then ⟨j.val.val, by omega⟩
    else ⟨j.val.val - 1, by
      have hne : j.val.val ≠ m.val := fun hv ↦ j.property (Fin.ext hv); omega⟩
  left_inv t := by
    ext
    dsimp only
    by_cases h1 : t.val < m.val
    · simp [h1]
    · have h2 : ¬ (t.val + 1 < m.val) := by omega
      simp [h1, h2]
  right_inv j := by
    have hne : j.val.val ≠ m.val := fun hv ↦ j.property (Fin.ext hv)
    ext
    dsimp only
    by_cases h1 : j.val.val < m.val
    · simp [h1]
    · have h2 : ¬ (j.val.val - 1 < m.val) := by omega
      simp [h1, h2]
      omega

/-- Splitting `Fin k → ZMod N` into the `k - 1` coordinates other than `m` and coordinate `m`. -/
def splitCoordEquiv {N k : ℕ} (m : Fin k) :
    (Fin k → ZMod N) ≃ ({i : Fin k // i ≠ m} → ZMod N) × ZMod N where
  toFun x := (fun i ↦ x i.val, x m)
  invFun p i := if h : i = m then p.2 else p.1 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases h : i = m
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ (by simp)
    ext i; simp [i.property]

theorem splitCoordEquiv_symm_apply_self {N k : ℕ} (m : Fin k)
    (p : ({i : Fin k // i ≠ m} → ZMod N) × ZMod N) :
    (splitCoordEquiv m).symm p m = p.2 := by
  simp [splitCoordEquiv]

theorem splitCoordEquiv_symm_apply_ne {N k : ℕ} (m : Fin k)
    (p : ({i : Fin k // i ≠ m} → ZMod N) × ZMod N) {i : Fin k} (hi : i ≠ m) :
    (splitCoordEquiv m).symm p i = p.1 ⟨i, hi⟩ := by
  simp [splitCoordEquiv, hi]

/-- Coordinate-`m` average of a function on `Fin k → ZMod N`. -/
noncomputable def avgCoord {N k : ℕ} [NeZero N] (m : Fin k) (B : (Fin k → ZMod N) → ℝ)
    (x : Fin k → ZMod N) : ℝ :=
  (∑ v : ZMod N, B (Function.update x m v)) / (N : ℝ)

theorem avgCoord_def {N k : ℕ} [NeZero N] (m : Fin k) (B : (Fin k → ZMod N) → ℝ)
    (x : Fin k → ZMod N) :
    avgCoord m B x = (∑ v : ZMod N, B (Function.update x m v)) / (N : ℝ) := rfl

@[simp]
theorem avgCoord_zero {N k : ℕ} [NeZero N] (m : Fin k) (x : Fin k → ZMod N) :
    avgCoord m (0 : (Fin k → ZMod N) → ℝ) x = 0 := by
  simp [avgCoord]

theorem avgCoord_omitsCoord {N k : ℕ} [NeZero N] (m : Fin k) (B : (Fin k → ZMod N) → ℝ) :
    OmitsCoord m (avgCoord m B) := by
  intro x y hxy
  unfold avgCoord
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ congrArg B ?_
  ext i
  by_cases hi : i = m
  · subst hi; simp
  · simp [hi, hxy i hi]

theorem boxAvg_mul_avgCoord {N k : ℕ} [NeZero N] (m : Fin k)
    {A B : (Fin k → ZMod N) → ℝ} (hA : OmitsCoord m A) :
    boxAvg (fun x ↦ A x * avgCoord m B x) = boxAvg (fun x ↦ A x * B x) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  simp only [boxAvg_def, avgCoord_def]
  congr 1
  rw [← Equiv.sum_comp (splitCoordEquiv m).symm, ← Equiv.sum_comp (splitCoordEquiv m).symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  have hA_indep : ∀ v₁ v₂ : ZMod N,
      A ((splitCoordEquiv m).symm (rest, v₁)) = A ((splitCoordEquiv m).symm (rest, v₂)) :=
    fun v₁ v₂ ↦ hA _ _ fun i hi ↦ by simp [splitCoordEquiv, hi]
  have hupd : ∀ u v : ZMod N,
      Function.update ((splitCoordEquiv m).symm (rest, u)) m v =
        (splitCoordEquiv m).symm (rest, v) := fun u v ↦ by
    ext i
    by_cases hi : i = m
    · subst hi; simp [splitCoordEquiv]
    · simp [splitCoordEquiv, hi]
  have hterm : ∀ u : ZMod N,
      A ((splitCoordEquiv m).symm (rest, u)) *
        ((∑ v : ZMod N, B (Function.update ((splitCoordEquiv m).symm (rest, u)) m v)) /
          (N : ℝ)) =
      (∑ v : ZMod N, A ((splitCoordEquiv m).symm (rest, v)) *
        B ((splitCoordEquiv m).symm (rest, v))) / (N : ℝ) := by
    intro u
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hupd u v, hA_indep u v]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hNpos.ne'

theorem boxAvg_avgCoord {N k : ℕ} [NeZero N] (m : Fin k) (B : (Fin k → ZMod N) → ℝ) :
    boxAvg (avgCoord m B) = boxAvg B := by
  simpa using boxAvg_mul_avgCoord m (A := fun _ ↦ (1 : ℝ)) (B := B) (fun _ _ _ ↦ rfl)

theorem isUnit_sub_natCast_of_coprime_factorial {N k : ℕ}
    (hcop : Nat.Coprime N (k - 1).factorial) {i j : Fin k} (hij : i ≠ j) :
    IsUnit (((i.val : ℤ) - (j.val : ℤ)) : ZMod N) := by
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : j.val - i.val ∣ (k - 1).factorial :=
      Nat.dvd_factorial (by omega) (by omega)
    have hcop' : Nat.Coprime (j.val - i.val) N := hcop.symm.coprime_dvd_left hdvd
    have hu : IsUnit (((j.val - i.val : ℕ) : ZMod N)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop'
    have hcast : (((i.val : ℤ) - (j.val : ℤ)) : ZMod N) =
        -((j.val - i.val : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hlt.le]; push_cast; ring
    rw [hcast]
    exact hu.neg
  · have hdvd : i.val - j.val ∣ (k - 1).factorial :=
      Nat.dvd_factorial (by omega) (by omega)
    have hcop' : Nat.Coprime (i.val - j.val) N := hcop.symm.coprime_dvd_left hdvd
    have hu : IsUnit (((i.val - j.val : ℕ) : ZMod N)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop'
    have hcast : (((i.val : ℤ) - (j.val : ℤ)) : ZMod N) =
        ((i.val - j.val : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hgt.le]; push_cast; ring
    rw [hcast]
    exact hu

/-- Exact hypergraph parametrization of `zmodAPCountGF k f` for every `k ≥ 2`. -/
theorem zmodAPCountGF_eq_hypergraph {N k : ℕ} [NeZero N] (hk : 2 ≤ k) (f : ZMod N → ℝ) :
    zmodAPCountGF k f = boxAvg (fun x : Fin k → ZMod N ↦ ∏ j : Fin k, f (apForm j x)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hsum_split : ∀ g : Fin k → ZMod N,
      (∑ i : Fin k, g i) =
      g i0 + g i1 + ∑ i : {i : Fin k // 2 ≤ i.val}, g i.val := by
    intro g
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i0)]
    have h1mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) g h1mem, ← add_assoc]
    congr 1
    rw [Finset.sum_subtype ((Finset.univ.erase i0).erase i1)
      (p := fun i : Fin k ↦ 2 ≤ i.val) (fun i ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, i0, i1]
        omega)]
  let e : (Fin k → ZMod N) ≃ (ZMod N × ZMod N) × ({i : Fin k // 2 ≤ i.val} → ZMod N) :=
    { toFun := fun x ↦
        ((∑ i : Fin k, (i.val : ZMod N) * x i, - ∑ i : Fin k, x i), fun i ↦ x i.val)
      invFun := fun ⟨⟨a, d⟩, rest⟩ i ↦
        if h0 : i = i0 then
          -d - (a - ∑ t : {t : Fin k // 2 ≤ t.val}, (t.val.val : ZMod N) * rest t) -
            ∑ t : {t : Fin k // 2 ≤ t.val}, rest t
        else if h1 : i = i1 then
          a - ∑ t : {t : Fin k // 2 ≤ t.val}, (t.val.val : ZMod N) * rest t
        else
          rest ⟨i, by
            have h0' : i.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
            have h1' : i.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
            omega⟩
      left_inv := fun x ↦ by
        ext i
        dsimp only
        have hs1 := hsum_split (fun t : Fin k ↦ (t.val : ZMod N) * x t)
        have hs0 := hsum_split x
        simp only [i0, i1, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at hs1
        split_ifs with h0 h1
        · subst h0; rw [hs1, hs0]; ring
        · subst h1; rw [hs1]; ring
        · rfl
      right_inv := fun ⟨⟨a, d⟩, rest⟩ ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · dsimp only
          rw [hsum_split]
          have hrest : (∑ t : {t : Fin k // 2 ≤ t.val},
              (t.val.val : ZMod N) *
                (if h0 : t.val = i0 then
                  -d - (a - ∑ s : {s : Fin k // 2 ≤ s.val}, (s.val.val : ZMod N) * rest s) -
                    ∑ s : {s : Fin k // 2 ≤ s.val}, rest s
                 else if h1 : t.val = i1 then
                   a - ∑ s : {s : Fin k // 2 ≤ s.val}, (s.val.val : ZMod N) * rest s
                 else rest ⟨t.val, by
                   have h0' : t.val.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
                   have h1' : t.val.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
                   omega⟩)) =
              ∑ t : {t : Fin k // 2 ≤ t.val}, (t.val.val : ZMod N) * rest t := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have ht0 : t.val ≠ i0 := by
                intro h; have := t.property; rw [h] at this; simp [i0] at this
            have ht1 : t.val ≠ i1 := by
                intro h; have := t.property; rw [h] at this; simp [i1] at this
            simp [ht0, ht1]
          rw [hrest]
          simp [h01.symm, i0, i1]
        · dsimp only
          rw [hsum_split]
          have hrest : (∑ t : {t : Fin k // 2 ≤ t.val},
              (if h0 : t.val = i0 then
                -d - (a - ∑ s : {s : Fin k // 2 ≤ s.val}, (s.val.val : ZMod N) * rest s) -
                  ∑ s : {s : Fin k // 2 ≤ s.val}, rest s
               else if h1 : t.val = i1 then
                 a - ∑ s : {s : Fin k // 2 ≤ s.val}, (s.val.val : ZMod N) * rest s
               else rest ⟨t.val, by
                 have h0' : t.val.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
                 have h1' : t.val.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
                 omega⟩)) =
              ∑ t : {t : Fin k // 2 ≤ t.val}, rest t := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have ht0 : t.val ≠ i0 := by
                intro h; have := t.property; rw [h] at this; simp [i0] at this
            have ht1 : t.val ≠ i1 := by
                intro h; have := t.property; rw [h] at this; simp [i1] at this
            simp [ht0, ht1]
          rw [hrest]
          simp only [↓reduceDIte, h01.symm]
          ring
        · ext t
          have ht0 : t.val ≠ i0 := by intro h; have := t.property; rw [h] at this; simp [i0] at this
          have ht1 : t.val ≠ i1 := by intro h; have := t.property; rw [h] at this; simp [i1] at this
          simp [ht0, ht1] }
  have hcard_tail : Fintype.card {i : Fin k // 2 ≤ i.val} = k - 2 := by
    let et : {i : Fin k // 2 ≤ i.val} ≃ Fin (k - 2) :=
      { toFun := fun i ↦ ⟨i.val.val - 2, by have := i.property; omega⟩
        invFun := fun m ↦ ⟨⟨m.val + 2, by omega⟩, by simp⟩
        left_inv := fun i ↦ by ext; dsimp only; have := i.property; omega
        right_inv := fun m ↦ by ext; dsimp only; omega }
    rw [Fintype.card_congr et, Fintype.card_fin]
  simp only [zmodAPCountGF_def, boxAvg_def]
  have hsum :
      (∑ x : Fin k → ZMod N, ∏ j : Fin k, f (apForm j x)) =
      (N : ℝ) ^ (k - 2) *
        (∑ a : ZMod N, ∑ d : ZMod N, ∏ j : Fin k, f (a + (j.val : ZMod N) * d)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ a d : ZMod N,
        (∑ rest : {i : Fin k // 2 ≤ i.val} → ZMod N,
          ∏ j : Fin k, f (apForm j (e.symm ((a, d), rest)))) =
        (N : ℝ) ^ (k - 2) * ∏ j : Fin k, f (a + (j.val : ZMod N) * d) := by
      intro a d
      have harg : ∀ rest j, apForm j (e.symm ((a, d), rest)) = a + (j.val : ZMod N) * d := by
        intro rest j
        rw [apForm_eq_add_mul]
        have h1 : (∑ i : Fin k, (i.val : ZMod N) * e.symm ((a, d), rest) i) = a :=
          congrArg (fun p ↦ p.1.1) (e.apply_symm_apply ((a, d), rest))
        have h2 : (- ∑ i : Fin k, e.symm ((a, d), rest) i) = d :=
          congrArg (fun p ↦ p.1.2) (e.apply_symm_apply ((a, d), rest))
        rw [h1, h2]
      simp_rw [harg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_tail, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hsum]
  have hpow : (N : ℝ) ^ k = (N : ℝ) ^ (k - 2) * (N : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hNpos.ne')]

/-! ### Section 2: Linear Forms Family for CFZ Majorant Removal -/

/-- Evaluation of a cube point `x : Fin k → Bool → ZMod N` at vertex `ω : Fin k → Bool`. -/
def evalCube {N k : ℕ} (x : Fin k → Bool → ZMod N) (ω : Fin k → Bool) : Fin k → ZMod N :=
  fun i ↦ x i (ω i)

theorem evalCube_apply {N k : ℕ} (x : Fin k → Bool → ZMod N) (ω : Fin k → Bool) (i : Fin k) :
    evalCube x ω i = x i (ω i) := rfl

/-- The index set of cube vertices active for coordinate `j` at Cauchy–Schwarz stage `ℓ`:
`ω j = false` and `ω (dropEquiv m t) = false` for all `t ≥ ℓ`. -/
def cfzCubes {k : ℕ} (m j : Fin k) (ℓ : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun ω ↦
    ω j = false ∧ ∀ t : Fin (k - 1), ℓ ≤ t.val → ω (dropEquiv m t).val = false

theorem cfzCubes_zero_self {k : ℕ} (m : Fin k) :
    cfzCubes m m 0 = {fun _ ↦ false} := by
  ext ω
  simp only [cfzCubes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.zero_le, forall_const]
  constructor
  · rintro ⟨hm, hall⟩
    funext i
    by_cases hi : i = m
    · subst hi; exact hm
    · simpa using hall ((dropEquiv m).symm ⟨i, hi⟩)
  · rintro rfl; exact ⟨rfl, fun _ ↦ rfl⟩

theorem cfzCubes_zero_ne {k : ℕ} {m j : Fin k} (hjm : j ≠ m) :
    cfzCubes m j 0 = {fun _ ↦ false, Function.update (fun _ ↦ false) m true} := by
  ext ω
  simp only [cfzCubes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Nat.zero_le, forall_const]
  constructor
  · rintro ⟨_, hall⟩
    cases hm : ω m
    · left
      funext i
      by_cases hi : i = m
      · subst hi; exact hm
      · simpa using hall ((dropEquiv m).symm ⟨i, hi⟩)
    · right
      funext i
      by_cases hi : i = m
      · subst hi; simp [hm]
      · simp only [Function.update_of_ne hi]
        simpa using hall ((dropEquiv m).symm ⟨i, hi⟩)
  · rintro (rfl | rfl)
    · exact ⟨rfl, fun _ ↦ rfl⟩
    · refine ⟨by simp [hjm], fun t ↦ ?_⟩
      simp [(dropEquiv m t).property]

private lemma cfzCubes_step_self {k : ℕ} (m : Fin k) {ℓ : ℕ} (hℓ : ℓ < k - 1) :
    cfzCubes m (dropEquiv m ⟨ℓ, hℓ⟩).val (ℓ + 1) =
      cfzCubes m (dropEquiv m ⟨ℓ, hℓ⟩).val ℓ := by
  ext ω
  simp only [cfzCubes, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hself, hall⟩
    refine ⟨hself, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with heq | hlt
    · have ht' : t = ⟨ℓ, hℓ⟩ := Fin.ext heq.symm
      subst ht'; exact hself
    · exact hall t hlt
  · rintro ⟨hself, hall⟩
    exact ⟨hself, fun t ht ↦ hall t (Nat.le_of_succ_le ht)⟩

private lemma cfzCubes_step_ne {k : ℕ} (m : Fin k) {ℓ : ℕ} (hℓ : ℓ < k - 1) {j : Fin k}
    (hj : j ≠ (dropEquiv m ⟨ℓ, hℓ⟩).val) :
    cfzCubes m j (ℓ + 1) =
      cfzCubes m j ℓ ∪ (cfzCubes m j ℓ).image
        (fun ω ↦ Function.update ω (dropEquiv m ⟨ℓ, hℓ⟩).val true) := by
  let j0 := (dropEquiv m ⟨ℓ, hℓ⟩).val
  ext ω
  simp only [cfzCubes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨hωj, hall⟩
    cases hω0 : ω j0
    · left
      refine ⟨hωj, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht with heq | hlt
      · have ht' : t = ⟨ℓ, hℓ⟩ := Fin.ext heq.symm
        subst ht'; exact hω0
      · exact hall t hlt
    · right
      refine ⟨Function.update ω j0 false, ⟨?_, ?_⟩, ?_⟩
      · rw [Function.update_of_ne hj]; exact hωj
      · intro t ht
        rcases eq_or_lt_of_le ht with heq | hlt
        · have ht' : t = ⟨ℓ, hℓ⟩ := Fin.ext heq.symm
          subst ht'; simp [j0]
        · have hne : (dropEquiv m t).val ≠ j0 := by
            intro heq
            have ht' : t = ⟨ℓ, hℓ⟩ := (dropEquiv m).injective (Subtype.ext heq)
            have : t.val = ℓ := congrArg Fin.val ht'
            omega
          rw [Function.update_of_ne hne]; exact hall t hlt
      · funext i
        by_cases hi : i = j0
        · subst hi; simp [j0, hω0]
        · simp [j0, hi]
  · rintro (⟨hωj, hall⟩ | ⟨ω', ⟨hω'j, hall'⟩, rfl⟩)
    · exact ⟨hωj, fun t ht ↦ hall t (Nat.le_of_succ_le ht)⟩
    · refine ⟨by rw [Function.update_of_ne hj]; exact hω'j, fun t ht ↦ ?_⟩
      have hne : (dropEquiv m t).val ≠ j0 := by
        intro heq
        have ht' : t = ⟨ℓ, hℓ⟩ := (dropEquiv m).injective (Subtype.ext heq)
        have : t.val = ℓ := congrArg Fin.val ht'
        omega
      rw [Function.update_of_ne hne]; exact hall' t (Nat.le_of_succ_le ht)

private lemma cfzCubes_top {k : ℕ} (m j : Fin k) :
    cfzCubes m j (k - 1) = Finset.univ.filter (fun ω : Fin k → Bool ↦ ω j = false) := by
  ext ω
  simp only [cfzCubes, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _ t ht
  exact absurd ht (not_le.mpr t.isLt)

/-- Master linear-form correlation bound for ANY subset of `{(j, ω) : ω j = false}` under
`HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν`. -/
theorem abs_cube_prod_mix_sub_one_le {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    {η : ℝ} {ν : ZMod N → ℝ}
    (hν : HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν)
    (w : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} → ℝ)
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) :
    |(∑ x : Fin k → Bool → ZMod N,
        ∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
          (w p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w p))) /
        ((N : ℝ) ^ (2 * k)) - 1| ≤ η := by
  let ι := {p : Fin k × (Fin k → Bool) // p.2 p.1 = false}
  -- Compute `Fintype.card ι = k * 2 ^ (k - 1)`.
  have hcard : Fintype.card ι = k * 2 ^ (k - 1) := by
    let eι : ι ≃ Fin k × (Fin (k - 1) → Bool) :=
      { toFun := fun p ↦ (p.val.1, fun t ↦ p.val.2 (dropEquiv p.val.1 t).val)
        invFun := fun q ↦
          ⟨(q.1, fun i ↦ if h : i = q.1 then false else q.2 ((dropEquiv q.1).symm ⟨i, h⟩)),
            by simp⟩
        left_inv := fun ⟨⟨j, ω⟩, hω⟩ ↦ by
          apply Subtype.ext
          refine Prod.ext rfl ?_
          funext i
          by_cases hi : i = j
          · subst hi; simp only [↓reduceDIte]; exact hω.symm
          · simp [hi]
        right_inv := fun ⟨j, g⟩ ↦ by
          refine Prod.ext rfl ?_
          funext t
          simp [(dropEquiv j t).property] }
    rw [Fintype.card_congr eι, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  -- Variable reindexing `Fin k × Bool ≃ Fin (2 * k)`.
  let eVar : (Fin k × Bool) ≃ Fin (2 * k) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + (if p.2 then 1 else 0),
        by rcases p with ⟨i, b⟩; dsimp only; split_ifs <;> omega⟩
      invFun := fun a ↦ (⟨a.val / 2, by omega⟩, a.val % 2 = 1)
      left_inv := fun ⟨i, b⟩ ↦ by
        cases b
        · simp [Nat.mul_div_right _ (by omega : 0 < 2)]
        · ext
          · simp; omega
          · simp
      right_inv := fun a ↦ by
        ext
        dsimp only
        split_ifs with h
        · simp only [decide_eq_true_eq] at h; omega
        · simp only [decide_eq_true_eq] at h; omega }
  let c : ι → Fin (2 * k) → ℤ := fun p a ↦
    let q := eVar.symm a
    if q.2 = p.val.2 q.1 then (q.1.val : ℤ) - (p.val.1.val : ℤ) else 0
  have hc_eval : ∀ (y : Fin (2 * k) → ZMod N) (p : ι),
      (∑ a : Fin (2 * k), (c p a : ZMod N) * y a) =
      apForm p.val.1 (evalCube (fun i b ↦ y (eVar (i, b))) p.val.2) := by
    intro y p
    rw [← Equiv.sum_comp eVar, Fintype.sum_prod_type]
    unfold apForm evalCube
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    cases hω : p.val.2 i <;> simp [c, hω]
  have hnz : ∀ p : ι, ∃ a : Fin (2 * k), c p a ≠ 0 := by
    intro p
    let i : Fin k := if p.val.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi : i.val ≠ p.val.1.val := by
      dsimp only [i]
      split_ifs with h0 <;> simp <;> omega
    refine ⟨eVar (i, p.val.2 i), ?_⟩
    simp only [c, Equiv.symm_apply_apply, ↓reduceIte]
    omega
  have hcL : ∀ (p : ι) (a : Fin (2 * k)), |c p a| ≤ (k : ℤ) := by
    intro p a
    dsimp only [c]
    split_ifs
    · have h1 := (eVar.symm a).1.isLt
      have h2 := p.val.1.isLt
      rw [abs_le]; constructor <;> omega
    · simp
  have hlin : ∀ p₁ p₂ : ι, p₁ ≠ p₂ → ∃ a b : Fin (2 * k),
      c p₁ a * c p₂ b ≠ c p₁ b * c p₂ a := by
    intro p₁ p₂ hne
    by_cases hj : p₁.val.1 = p₂.val.1
    · have hω : p₁.val.2 ≠ p₂.val.2 := fun h ↦
        hne (Subtype.ext (Prod.ext hj h))
      have hex : ∃ i : Fin k, p₁.val.2 i ≠ p₂.val.2 i := by
        by_contra! hall
        exact hω (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hij : i ≠ p₁.val.1 := by
        intro heq
        have h1 : p₁.val.2 p₁.val.1 = false := p₁.property
        have h2 : p₂.val.2 p₁.val.1 = false := by rw [hj]; exact p₂.property
        exact hi (by rw [heq, h1, h2])
      have hval : i.val ≠ p₁.val.1.val := fun hv ↦ hij (Fin.ext hv)
      refine ⟨eVar (i, p₁.val.2 i), eVar (i, p₂.val.2 i), ?_⟩
      simp only [c, Equiv.symm_apply_apply, ↓reduceIte, hi, hi.symm, mul_zero, ← hj]
      have hd : (i.val : ℤ) - (p₁.val.1.val : ℤ) ≠ 0 := by omega
      exact mul_ne_zero hd hd
    · have hval : p₁.val.1.val ≠ p₂.val.1.val := fun hv ↦ hj (Fin.ext hv)
      refine ⟨eVar (p₂.val.1, p₁.val.2 p₂.val.1), eVar (p₁.val.1, p₂.val.2 p₁.val.1), ?_⟩
      simp only [c, Equiv.symm_apply_apply, ↓reduceIte, sub_self, ite_self, mul_zero]
      have hd1 : (p₂.val.1.val : ℤ) - (p₁.val.1.val : ℤ) ≠ 0 := by omega
      have hd2 : (p₁.val.1.val : ℤ) - (p₂.val.1.val : ℤ) ≠ 0 := by omega
      exact mul_ne_zero hd1 hd2
  have hmain := abs_expect_prod_mix_sub_one_le hν hcard.le c hnz hcL hlin w hw
  let eX : (Fin (2 * k) → ZMod N) ≃ (Fin k → Bool → ZMod N) :=
    { toFun := fun y i b ↦ y (eVar (i, b))
      invFun := fun x a ↦ x (eVar.symm a).1 (eVar.symm a).2
      left_inv := fun y ↦ by ext a; simp
      right_inv := fun x ↦ by ext i b; simp }
  have hsum_eq :
      (∑ x : Fin k → Bool → ZMod N,
        ∏ p : ι, (w p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - w p))) =
      ∑ y : Fin (2 * k) → ZMod N,
        ∏ p : ι, (w p * ν (∑ a : Fin (2 * k), (c p a : ZMod N) * y a) + (1 - w p)) := by
    rw [← Equiv.sum_comp eX]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
    rw [hc_eval y p]; rfl
  rw [hsum_eq]
  exact hmain

/-- Cauchy–Schwarz stage `ℓ` for CFZ majorant removal. -/
private noncomputable def cfzStage {N k : ℕ} [NeZero N] (m : Fin k) (ν : ZMod N → ℝ)
    (w : Fin k → ℝ) (u : Fin k → (Fin k → ZMod N) → ℝ) (ℓ : ℕ) : ℝ :=
  (∑ x : Fin k → Bool → ZMod N,
    (∏ ω ∈ cfzCubes m m ℓ, (ν (apForm m (evalCube x ω)) - 1)) *
    (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ),
      ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
        (w (dropEquiv m t).val * ν (apForm (dropEquiv m t).val (evalCube x ω)) +
          (1 - w (dropEquiv m t).val))) *
    (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ ≤ t.val),
      ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
        u (dropEquiv m t).val (evalCube x ω))) / ((N : ℝ) ^ (2 * k))

/-- **CFZ Majorant Removal Lemma**: replacing `ν(apForm m x)` by `1` against `F(x)^2` incurs an
error bounded by `4 * η ^ (1 / 2^(k - 1))` (expressed purely via natural-number powers). -/
theorem cfz_majorant_removal {N k : ℕ} [NeZero N] (hk : 2 ≤ k) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) {ν : ZMod N → ℝ} (hν0 : ∀ z, 0 ≤ ν z)
    (hν : HasGenLinearFormsCond (2 * k) (k * 2 ^ (k - 1)) k η ν)
    (m : Fin k) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (u : Fin k → (Fin k → ZMod N) → ℝ)
    (homit : ∀ j, OmitsCoord j (u j))
    (hbd : ∀ j x, |u j x| ≤ w j * ν (apForm j x) + (1 - w j)) :
    |boxAvg (fun x : Fin k → ZMod N ↦
        (ν (apForm m x) - 1) *
          (avgCoord m (fun y ↦ ∏ j ∈ Finset.univ.erase m, u j y) x) ^ 2)| ^ (2 ^ (k - 1)) ≤
      4 ^ (2 ^ (k - 1)) * η := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let W : Fin k → ZMod N → ℝ := fun j z ↦ w j * ν z + (1 - w j)
  have hW_nn : ∀ j z, 0 ≤ W j z := fun j z ↦
    add_nonneg (mul_nonneg (hw j).1 (hν0 z)) (sub_nonneg.mpr (hw j).2)
  let F : (Fin k → ZMod N) → ℝ := avgCoord m (fun y ↦ ∏ j ∈ Finset.univ.erase m, u j y)
  -- Step 1: Identify stage `0` with `boxAvg (fun x ↦ (ν (apForm m x) - 1) * (F x) ^ 2)`.
  have hstage0 :
      boxAvg (fun x ↦ (ν (apForm m x) - 1) * (F x) ^ 2) = cfzStage m ν w u 0 := by
    let e0 : (Fin k → Bool → ZMod N) ≃
        (({i : Fin k // i ≠ m} → ZMod N) × ({i : Fin k // i ≠ m} → ZMod N)) ×
          (ZMod N × ZMod N) :=
      { toFun := fun x ↦ ((fun i ↦ x i.val false, fun i ↦ x i.val true), (x m false, x m true))
        invFun := fun ⟨⟨rf, rt⟩, ⟨vf, vt⟩⟩ i b ↦
          if h : i = m then (if b then vt else vf) else (if b then rt ⟨i, h⟩ else rf ⟨i, h⟩)
        left_inv := fun x ↦ by
          ext i b
          by_cases h : i = m
          · subst h; cases b <;> simp
          · cases b <;> simp [h]
        right_inv := fun ⟨⟨rf, rt⟩, ⟨vf, vt⟩⟩ ↦ by
          refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (by simp) (by simp))
          · ext i; simp [i.property]
          · ext i; simp [i.property] }
    have hcard_sub : Fintype.card {i : Fin k // i ≠ m} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    -- Rewrite LHS in terms of `rest : {i // i ≠ m} → ZMod N`.
    have hlhs :
        boxAvg (fun x ↦ (ν (apForm m x) - 1) * (F x) ^ 2) =
        (∑ rest : {i : Fin k // i ≠ m} → ZMod N,
          (ν (apForm m ((splitCoordEquiv m).symm (rest, 0))) - 1) *
            (∑ v : ZMod N,
              ∏ t : Fin (k - 1),
                u (dropEquiv m t).val ((splitCoordEquiv m).symm (rest, v))) ^ 2) /
          ((N : ℝ) ^ (k + 1)) := by
      rw [boxAvg_def]
      rw [← Equiv.sum_comp (splitCoordEquiv m).symm, Fintype.sum_prod_type]
      have hterm : ∀ rest : {i : Fin k // i ≠ m} → ZMod N,
          (∑ u0 : ZMod N,
            (ν (apForm m ((splitCoordEquiv m).symm (rest, u0))) - 1) *
              (F ((splitCoordEquiv m).symm (rest, u0))) ^ 2) =
          (N : ℝ) * ((ν (apForm m ((splitCoordEquiv m).symm (rest, 0))) - 1) *
            ((∑ v : ZMod N,
              ∏ t : Fin (k - 1),
                u (dropEquiv m t).val ((splitCoordEquiv m).symm (rest, v))) / (N : ℝ)) ^ 2) := by
        intro rest
        have hconst : ∀ u0 : ZMod N,
            (ν (apForm m ((splitCoordEquiv m).symm (rest, u0))) - 1) *
              (F ((splitCoordEquiv m).symm (rest, u0))) ^ 2 =
            (ν (apForm m ((splitCoordEquiv m).symm (rest, 0))) - 1) *
              ((∑ v : ZMod N,
                ∏ t : Fin (k - 1),
                  u (dropEquiv m t).val ((splitCoordEquiv m).symm (rest, v))) / (N : ℝ)) ^ 2 := by
          intro u0
          have hap : apForm m ((splitCoordEquiv m).symm (rest, u0)) =
              apForm m ((splitCoordEquiv m).symm (rest, 0)) :=
            apForm_eq_of_eq_ne m fun i hi ↦ by simp [splitCoordEquiv, hi]
          rw [hap]
          congr 2
          unfold F avgCoord
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hupd : Function.update ((splitCoordEquiv m).symm (rest, u0)) m v =
              (splitCoordEquiv m).symm (rest, v) := by
            ext i
            by_cases hi : i = m
            · subst hi; simp [splitCoordEquiv]
            · simp [splitCoordEquiv, hi]
          rw [hupd]
          dsimp only
          rw [Finset.prod_subtype (Finset.univ.erase m) (p := fun j : Fin k ↦ j ≠ m)
            (fun j ↦ by simp) (fun j ↦ u j ((splitCoordEquiv m).symm (rest, v)))]
          exact (Fintype.prod_equiv (dropEquiv m) _ _ fun _ ↦ rfl).symm
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum, div_pow, ← mul_div_assoc, ← Finset.sum_div]
      have hne : (N : ℝ) ≠ 0 := hNpos.ne'
      have hpow : (N : ℝ) ^ (k + 1) = (N : ℝ) ^ k * (N : ℝ) := by rw [pow_succ]
      rw [hpow]
      field_simp [hne]
    -- Rewrite RHS (`cfzStage m ν w u 0`) to the same expression.
    have hrhs :
        cfzStage m ν w u 0 =
        (∑ rest : {i : Fin k // i ≠ m} → ZMod N,
          (ν (apForm m ((splitCoordEquiv m).symm (rest, 0))) - 1) *
            (∑ v : ZMod N,
              ∏ t : Fin (k - 1),
                u (dropEquiv m t).val ((splitCoordEquiv m).symm (rest, v))) ^ 2) /
          ((N : ℝ) ^ (k + 1)) := by
      unfold cfzStage
      have hf0 : Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < 0) = ∅ := by
        ext t; simp
      have hf1 : Finset.univ.filter (fun t : Fin (k - 1) ↦ 0 ≤ t.val) = Finset.univ := by
        ext t; simp
      simp_rw [hf0, hf1, cfzCubes_zero_self, Finset.prod_empty, mul_one, Finset.prod_singleton]
      rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hbody : ∀ rf rt : {i : Fin k // i ≠ m} → ZMod N,
          (∑ p : ZMod N × ZMod N,
            (ν (apForm m (evalCube (e0.symm ((rf, rt), p)) (fun _ ↦ false))) - 1) *
              ∏ t : Fin (k - 1),
                ∏ ω ∈ cfzCubes m (dropEquiv m t).val 0,
                  u (dropEquiv m t).val (evalCube (e0.symm ((rf, rt), p)) ω)) =
          (ν (apForm m ((splitCoordEquiv m).symm (rf, 0))) - 1) *
            (∑ v : ZMod N,
              ∏ t : Fin (k - 1),
                u (dropEquiv m t).val ((splitCoordEquiv m).symm (rf, v))) ^ 2 := by
        intro rf rt
        rw [Fintype.sum_prod_type]
        have hpair : ∀ vf vt : ZMod N,
            (ν (apForm m (evalCube (e0.symm ((rf, rt), (vf, vt))) (fun _ ↦ false))) - 1) *
              (∏ t : Fin (k - 1),
                ∏ ω ∈ cfzCubes m (dropEquiv m t).val 0,
                  u (dropEquiv m t).val (evalCube (e0.symm ((rf, rt), (vf, vt))) ω)) =
            (ν (apForm m ((splitCoordEquiv m).symm (rf, 0))) - 1) *
              ((∏ t : Fin (k - 1), u (dropEquiv m t).val ((splitCoordEquiv m).symm (rf, vf))) *
               (∏ t : Fin (k - 1), u (dropEquiv m t).val ((splitCoordEquiv m).symm (rf, vt)))) := by
          intro vf vt
          have hap : apForm m (evalCube (e0.symm ((rf, rt), (vf, vt))) (fun _ ↦ false)) =
              apForm m ((splitCoordEquiv m).symm (rf, 0)) := by
            unfold apForm evalCube
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = m
            · subst hi; simp
            · simp [e0, splitCoordEquiv, hi]
          rw [hap]
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [cfzCubes_zero_ne (dropEquiv m t).property]
          have hne_upd :
              (fun _ : Fin k ↦ false) ≠ Function.update (fun _ : Fin k ↦ false) m true := by
            intro h
            have := congrFun h m
            simp at this
          rw [Finset.prod_pair hne_upd]
          have hev0 : evalCube (e0.symm ((rf, rt), (vf, vt))) (fun _ ↦ false) =
              (splitCoordEquiv m).symm (rf, vf) := by
            ext i
            by_cases hi : i = m
            · subst hi; simp [evalCube, e0, splitCoordEquiv]
            · simp [evalCube, e0, splitCoordEquiv, hi]
          have hev1 : evalCube (e0.symm ((rf, rt), (vf, vt)))
              (Function.update (fun _ ↦ false) m true) = (splitCoordEquiv m).symm (rf, vt) := by
            ext i
            by_cases hi : i = m
            · subst hi; simp [evalCube, e0, splitCoordEquiv]
            · simp [evalCube, e0, splitCoordEquiv, hi]
          rw [hev0, hev1]
        simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      simp_rw [hbody, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_sub, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
      have hpow : (N : ℝ) ^ (2 * k) = (N : ℝ) ^ (k - 1) * (N : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hNpos.ne')]
    rw [hlhs, hrhs]
  -- Step 2: Inductive Cauchy–Schwarz bound `(cfzStage ℓ)^2 ≤ (1 + η) * cfzStage (ℓ + 1)`
  -- and nonnegativity `0 ≤ cfzStage (ℓ + 1)`.
  have hstep : ∀ ℓ : ℕ, ℓ < k - 1 →
      (cfzStage m ν w u ℓ) ^ 2 ≤ (1 + η) * cfzStage m ν w u (ℓ + 1) ∧
        0 ≤ cfzStage m ν w u (ℓ + 1) := by
    intro ℓ hℓ
    let t0 : Fin (k - 1) := ⟨ℓ, hℓ⟩
    let j0 : Fin k := (dropEquiv m t0).val
    have hj0m : j0 ≠ m := (dropEquiv m t0).property
    let eCoord : (Fin k → Bool → ZMod N) ≃
        ((({i : Fin k // i ≠ j0} → Bool → ZMod N) × ZMod N) × ZMod N) :=
      { toFun := fun x ↦ ((fun i ↦ x i.val, x j0 true), x j0 false)
        invFun := fun p i b ↦
          if h : i = j0 then (if b then p.1.2 else p.2) else p.1.1 ⟨i, h⟩ b
        left_inv := fun x ↦ by
          ext i b
          by_cases h : i = j0
          · subst h; cases b <;> simp
          · simp [h]
        right_inv := fun ⟨⟨rest, t⟩, f⟩ ↦ by
          refine Prod.ext (Prod.ext ?_ (by simp)) (by simp)
          ext i b; simp [i.property] }
    let S := ({i : Fin k // i ≠ j0} → Bool → ZMod N) × ZMod N
    let U0 : S → ℝ := fun s ↦
      ∏ ω ∈ cfzCubes m j0 ℓ, u j0 (evalCube (eCoord.symm (s, 0)) ω)
    let w0 : S → ℝ := fun s ↦
      ∏ ω ∈ cfzCubes m j0 ℓ, W j0 (apForm j0 (evalCube (eCoord.symm (s, 0)) ω))
    let A : S → ZMod N → ℝ := fun s v ↦
      (∏ ω ∈ cfzCubes m m ℓ, (ν (apForm m (evalCube (eCoord.symm (s, v)) ω)) - 1)) *
      (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ),
        ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
          W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube (eCoord.symm (s, v)) ω))) *
      (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val),
        ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
          u (dropEquiv m t).val (evalCube (eCoord.symm (s, v)) ω))
    have hw0_nn : ∀ s, 0 ≤ w0 s := fun s ↦
      Finset.prod_nonneg fun ω _ ↦ hW_nn j0 _
    have hU0_le : ∀ s, |U0 s| ≤ w0 s := fun s ↦ by
      dsimp only [U0, w0]
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun ω _ ↦ hbd j0 _)
    have hU0_indep_v : ∀ s v,
        (∏ ω ∈ cfzCubes m j0 ℓ, u j0 (evalCube (eCoord.symm (s, v)) ω)) = U0 s := by
      intro s v
      refine Finset.prod_congr rfl fun ω _ ↦ homit j0 _ _ fun i hi ↦ ?_
      simp [evalCube, eCoord, hi]
    have hge_split :
        Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ ≤ t.val) =
        insert t0 (Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t0]
      omega
    have ht0_not_ge : t0 ∉ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val) := by
      simp [t0]
    have hlt_split :
        Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ + 1) =
        insert t0 (Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t0]
      omega
    have ht0_not_lt : t0 ∉ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ) := by
      simp [t0]
    have hstage_eq :
        cfzStage m ν w u ℓ =
        (∑ s : S, U0 s * (∑ v : ZMod N, A s v)) / ((N : ℝ) ^ (2 * k)) := by
      unfold cfzStage
      congr 1
      rw [← Equiv.sum_comp eCoord.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hge_split, Finset.prod_insert ht0_not_ge]
      change _ * _ *
        ((∏ ω ∈ cfzCubes m j0 ℓ, u j0 (evalCube (eCoord.symm (s, v)) ω)) * _) = _
      rw [hU0_indep_v s v]
      dsimp only [A, W]
      ring
    -- Factor 1 bound: `(∑ s, w0 s) / N^(2k - 1) ≤ 1 + η`.
    have hfac1 : (∑ s : S, w0 s) / ((N : ℝ) ^ (2 * k - 1)) ≤ 1 + η := by
      have hw0_eq :
          (∑ s : S, w0 s) / ((N : ℝ) ^ (2 * k - 1)) =
          (∑ x : Fin k → Bool → ZMod N,
            ∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
              ((if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0) *
                ν (apForm p.val.1 (evalCube x p.val.2)) +
                (1 - (if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0)))) /
            ((N : ℝ) ^ (2 * k)) := by
        have hsum_x :
            (∑ x : Fin k → Bool → ZMod N,
              ∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
                ((if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0) *
                  ν (apForm p.val.1 (evalCube x p.val.2)) +
                  (1 - (if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0)))) =
            (N : ℝ) * ∑ s : S, w0 s := by
          rw [← Equiv.sum_comp eCoord.symm, Fintype.sum_prod_type]
          have hinner : ∀ s : S,
              (∑ v : ZMod N,
                ∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
                  ((if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0) *
                    ν (apForm p.val.1 (evalCube (eCoord.symm (s, v)) p.val.2)) +
                    (1 - (if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0)))) =
              (N : ℝ) * w0 s := by
            intro s
            have hpt : ∀ v : ZMod N,
                (∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
                  ((if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0) *
                    ν (apForm p.val.1 (evalCube (eCoord.symm (s, v)) p.val.2)) +
                    (1 - (if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0)))) =
                w0 s := by
              intro v
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦
                  p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ)]
              have hnot : (∏ p ∈ Finset.univ.filter
                  (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦
                    ¬ (p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ)),
                  ((if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0) *
                    ν (apForm p.val.1 (evalCube (eCoord.symm (s, v)) p.val.2)) +
                    (1 - (if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0)))) = 1 :=
                Finset.prod_eq_one fun p hp ↦ by
                  have hnp := (Finset.mem_filter.mp hp).2
                  simp [hnp]
              rw [hnot, mul_one]
              dsimp only [w0, W]
              refine Finset.prod_bij
                (fun p _ ↦ p.val.2)
                (fun p hp ↦ (Finset.mem_filter.mp hp).2.2)
                (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
                  apply Subtype.ext
                  exact Prod.ext
                    ((Finset.mem_filter.mp hp₁).2.1.trans
                      (Finset.mem_filter.mp hp₂).2.1.symm) h12)
                (fun ω hω ↦
                  ⟨⟨(j0, ω), (Finset.mem_filter.mp hω).2.1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hω⟩, rfl⟩)
                (fun p hp ↦ by
                  have hcond := (Finset.mem_filter.mp hp).2
                  simp only [hcond]
                  congr 3
                  exact apForm_eq_of_eq_ne j0 fun i hi ↦ by simp [evalCube, eCoord, hi])
            simp_rw [hpt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          simp_rw [hinner, ← Finset.mul_sum]
          rfl
        rw [hsum_x]
        have hpow : (N : ℝ) ^ (2 * k) = (N : ℝ) * (N : ℝ) ^ (2 * k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpow, mul_div_mul_left _ _ hNpos.ne']
      rw [hw0_eq]
      have hbd1 := abs_cube_prod_mix_sub_one_le hk hν
        (fun p ↦ if p.val.1 = j0 ∧ p.val.2 ∈ cfzCubes m j0 ℓ then w j0 else 0)
        (fun p ↦ by
          split_ifs
          · exact hw j0
          · exact ⟨le_rfl, zero_le_one⟩)
      exact (abs_sub_le_iff.mp hbd1).1 |> fun h ↦ by linarith
    -- Factor 2 identity: `(∑ s, w0 s * (∑ v, A s v)^2) / N^(2k + 1) = cfzStage (ℓ + 1)`.
    have hfac2 :
        (∑ s : S, w0 s * (∑ v : ZMod N, A s v) ^ 2) / ((N : ℝ) ^ (2 * k + 1)) =
        cfzStage m ν w u (ℓ + 1) := by
      have hindep_t : ∀ (rest : {i : Fin k // i ≠ j0} → Bool → ZMod N)
          (t₁ t₂ v : ZMod N),
          w0 (rest, t₁) = w0 (rest, t₂) ∧ A (rest, t₁) v = A (rest, t₂) v := by
        intro rest t₁ t₂ v
        have hev : ∀ (j : Fin k) (u0 : ZMod N), ∀ ω ∈ cfzCubes m j ℓ,
            evalCube (eCoord.symm ((rest, t₁), u0)) ω =
            evalCube (eCoord.symm ((rest, t₂), u0)) ω := by
          intro j u0 ω hω
          have hω0 : ω j0 = false := (Finset.mem_filter.mp hω).2.2 t0 le_rfl
          ext i
          by_cases hi : i = j0
          · subst hi; simp [evalCube, eCoord, hω0]
          · simp [evalCube, eCoord, hi]
        refine ⟨?_, ?_⟩
        · dsimp only [w0]
          exact Finset.prod_congr rfl fun ω hω ↦ by rw [hev j0 0 ω hω]
        · dsimp only [A]
          congr 1
          · congr 1
            · exact Finset.prod_congr rfl fun ω hω ↦ by rw [hev m v ω hω]
            · exact Finset.prod_congr rfl fun t _ ↦
                Finset.prod_congr rfl fun ω hω ↦ by rw [hev _ v ω hω]
          · exact Finset.prod_congr rfl fun t _ ↦
              Finset.prod_congr rfl fun ω hω ↦ by rw [hev _ v ω hω]
      let eSplit : (Fin k → Bool → ZMod N) ≃
          ({i : Fin k // i ≠ j0} → Bool → ZMod N) × ZMod N × ZMod N :=
        { toFun := fun x ↦ (fun i ↦ x i.val, x j0 true, x j0 false)
          invFun := fun ⟨rest, v1, v0⟩ i b ↦
            if h : i = j0 then (if b then v1 else v0) else rest ⟨i, h⟩ b
          left_inv := fun x ↦ by
            ext i b
            by_cases h : i = j0
            · subst h; cases b <;> simp
            · simp [h]
          right_inv := fun ⟨rest, v1, v0⟩ ↦ by
            refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
            ext i b; simp [i.property] }
      have hprod_double : ∀ (rest : {i : Fin k // i ≠ j0} → Bool → ZMod N) (v1 v0 : ZMod N)
          (j : Fin k) (hj : j ≠ j0) (G : (Fin k → ZMod N) → ℝ),
          (∏ ω ∈ cfzCubes m j (ℓ + 1), G (evalCube (eSplit.symm (rest, v1, v0)) ω)) =
          (∏ ω ∈ cfzCubes m j ℓ, G (evalCube (eCoord.symm ((rest, 0), v0)) ω)) *
          (∏ ω ∈ cfzCubes m j ℓ, G (evalCube (eCoord.symm ((rest, 0), v1)) ω)) := by
        intro rest v1 v0 j hj G
        rw [cfzCubes_step_ne m hℓ hj]
        have hdisj : Disjoint (cfzCubes m j ℓ)
            ((cfzCubes m j ℓ).image (fun ω ↦ Function.update ω j0 true)) := by
          rw [Finset.disjoint_left]
          intro ω hω1 hω2
          rcases Finset.mem_image.mp hω2 with ⟨ω', _, rfl⟩
          have hf : (Function.update ω' j0 true) j0 = false :=
            (Finset.mem_filter.mp hω1).2.2 t0 le_rfl
          simp at hf
        rw [Finset.prod_union hdisj, Finset.prod_image]
        · congr 1
          · refine Finset.prod_congr rfl fun ω hω ↦ congrArg G ?_
            have hω0 : ω j0 = false := (Finset.mem_filter.mp hω).2.2 t0 le_rfl
            ext i
            by_cases hi : i = j0
            · subst hi; simp [evalCube, eSplit, eCoord, hω0]
            · simp [evalCube, eSplit, eCoord, hi]
          · refine Finset.prod_congr rfl fun ω hω ↦ congrArg G ?_
            have hω0 : ω j0 = false := (Finset.mem_filter.mp hω).2.2 t0 le_rfl
            ext i
            by_cases hi : i = j0
            · subst hi; simp [evalCube, eSplit, eCoord, hω0]
            · simp [evalCube, eSplit, eCoord, hi]
        · intro ω₁ hω₁ ω₂ hω₂ heq
          ext i
          by_cases hi : i = j0
          · subst hi
            exact ((Finset.mem_filter.mp hω₁).2.2 t0 le_rfl).trans
              ((Finset.mem_filter.mp hω₂).2.2 t0 le_rfl).symm
          · have := congrFun heq i
            simpa [hi] using this
      have hsum_lhs :
          (∑ s : S, w0 s * (∑ v : ZMod N, A s v) ^ 2) =
          (N : ℝ) * ∑ rest : {i : Fin k // i ≠ j0} → Bool → ZMod N,
            ∑ v1 : ZMod N, ∑ v0 : ZMod N,
              w0 (rest, 0) * (A (rest, 0) v0 * A (rest, 0) v1) := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ rest : {i : Fin k // i ≠ j0} → Bool → ZMod N,
            (∑ t : ZMod N, w0 (rest, t) * (∑ v : ZMod N, A (rest, t) v) ^ 2) =
            (N : ℝ) * ∑ v1 : ZMod N, ∑ v0 : ZMod N,
              w0 (rest, 0) * (A (rest, 0) v0 * A (rest, 0) v1) := by
          intro rest
          have hconst : ∀ t : ZMod N,
              w0 (rest, t) * (∑ v : ZMod N, A (rest, t) v) ^ 2 =
              w0 (rest, 0) * (∑ v : ZMod N, A (rest, 0) v) ^ 2 := fun t ↦ by
            rw [(hindep_t rest t 0 0).1]
            congr 2
            exact Finset.sum_congr rfl fun v _ ↦ (hindep_t rest t 0 v).2
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          congr 1
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
        simp_rw [hinner, ← Finset.mul_sum]
      have hsum_rhs :
          (∑ x : Fin k → Bool → ZMod N,
            (∏ ω ∈ cfzCubes m m (ℓ + 1), (ν (apForm m (evalCube x ω)) - 1)) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ + 1),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val (ℓ + 1),
                W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω))) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val (ℓ + 1),
                u (dropEquiv m t).val (evalCube x ω))) =
          ∑ rest : {i : Fin k // i ≠ j0} → Bool → ZMod N,
            ∑ v1 : ZMod N, ∑ v0 : ZMod N,
              w0 (rest, 0) * (A (rest, 0) v0 * A (rest, 0) v1) := by
        rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v1 _ ↦ Finset.sum_congr rfl fun v0 _ ↦ ?_
        rw [hlt_split, Finset.prod_insert ht0_not_lt]
        have hself_eq :
            (∏ ω ∈ cfzCubes m j0 (ℓ + 1),
              W j0 (apForm j0 (evalCube (eSplit.symm (rest, v1, v0)) ω))) =
            w0 (rest, 0) := by
          rw [cfzCubes_step_self m hℓ]
          dsimp only [w0]
          refine Finset.prod_congr rfl fun ω _ ↦ congrArg (W j0) ?_
          exact apForm_eq_of_eq_ne j0 fun i hi ↦ by simp [evalCube, eSplit, eCoord, hi]
        have hm_eq := hprod_double rest v1 v0 m hj0m.symm (fun y ↦ ν (apForm m y) - 1)
        have hlt_eq :
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val (ℓ + 1),
                W (dropEquiv m t).val
                  (apForm (dropEquiv m t).val (evalCube (eSplit.symm (rest, v1, v0)) ω))) =
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
                W (dropEquiv m t).val
                  (apForm (dropEquiv m t).val (evalCube (eCoord.symm ((rest, 0), v0)) ω))) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
                W (dropEquiv m t).val
                  (apForm (dropEquiv m t).val (evalCube (eCoord.symm ((rest, 0), v1)) ω))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          have hne : (dropEquiv m t).val ≠ j0 := by
            intro heq
            have : t = t0 := (dropEquiv m).injective (Subtype.ext heq)
            have htlt := (Finset.mem_filter.mp ht).2
            have : t.val = ℓ := congrArg Fin.val this
            omega
          exact hprod_double rest v1 v0 _ hne (fun y ↦ W _ (apForm _ y))
        have hge_eq :
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val (ℓ + 1),
                u (dropEquiv m t).val (evalCube (eSplit.symm (rest, v1, v0)) ω)) =
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
                u (dropEquiv m t).val (evalCube (eCoord.symm ((rest, 0), v0)) ω)) *
            (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val ℓ,
                u (dropEquiv m t).val (evalCube (eCoord.symm ((rest, 0), v1)) ω)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          have hne : (dropEquiv m t).val ≠ j0 := by
            intro heq
            have : t = t0 := (dropEquiv m).injective (Subtype.ext heq)
            have htge := (Finset.mem_filter.mp ht).2
            have : t.val = ℓ := congrArg Fin.val this
            omega
          exact hprod_double rest v1 v0 _ hne (u _)
        change _ * ((∏ ω ∈ cfzCubes m j0 (ℓ + 1),
          W j0 (apForm j0 (evalCube (eSplit.symm (rest, v1, v0)) ω))) * _) * _ = _
        rw [hself_eq, hm_eq, hlt_eq, hge_eq]
        dsimp only [A]
        ring
      unfold cfzStage
      rw [hsum_lhs]
      change _ = (∑ x : Fin k → Bool → ZMod N,
        (∏ ω ∈ cfzCubes m m (ℓ + 1), (ν (apForm m (evalCube x ω)) - 1)) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < ℓ + 1),
          ∏ ω ∈ cfzCubes m (dropEquiv m t).val (ℓ + 1),
            W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω))) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin (k - 1) ↦ ℓ + 1 ≤ t.val),
          ∏ ω ∈ cfzCubes m (dropEquiv m t).val (ℓ + 1),
            u (dropEquiv m t).val (evalCube x ω))) / ((N : ℝ) ^ (2 * k))
      rw [hsum_rhs, pow_succ', mul_div_mul_left _ _ hNpos.ne']
    -- Nonnegativity of `cfzStage (ℓ + 1)` follows immediately from `hfac2`.
    have hnn : 0 ≤ cfzStage m ν w u (ℓ + 1) := by
      rw [← hfac2]
      exact div_nonneg (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw0_nn s) (sq_nonneg _))
        (pow_nonneg hNpos.le _)
    refine ⟨?_, hnn⟩
    rw [hstage_eq, div_pow]
    have habs :
        (∑ s : S, U0 s * (∑ v : ZMod N, A s v)) ^ 2 ≤
        (∑ s : S, w0 s * |∑ v : ZMod N, A s v|) ^ 2 := by
      have h1 : |∑ s : S, U0 s * (∑ v : ZMod N, A s v)| ≤
          ∑ s : S, w0 s * |∑ v : ZMod N, A s v| := by
        calc |∑ s : S, U0 s * (∑ v : ZMod N, A s v)|
          ≤ ∑ s : S, |U0 s * (∑ v : ZMod N, A s v)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : S, w0 s * |∑ v : ZMod N, A s v| := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hU0_le s) (abs_nonneg _)
      rw [← sq_abs (∑ s : S, U0 s * (∑ v : ZMod N, A s v))]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs := sq_sum_mul_le Finset.univ w0
      (fun s ↦ |∑ v : ZMod N, A s v|) (fun s _ ↦ hw0_nn s)
    simp only [sq_abs] at hcs
    have hpow_split :
        ((N : ℝ) ^ (2 * k)) ^ 2 = (N : ℝ) ^ (2 * k - 1) * (N : ℝ) ^ (2 * k + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc (∑ s : S, U0 s * (∑ v : ZMod N, A s v)) ^ 2 / ((N : ℝ) ^ (2 * k)) ^ 2
      ≤ ((∑ s : S, w0 s) * (∑ s : S, w0 s * (∑ v : ZMod N, A s v) ^ 2)) /
          ((N : ℝ) ^ (2 * k - 1) * (N : ℝ) ^ (2 * k + 1)) := by
          rw [← hpow_split]
          exact div_le_div_of_nonneg_right (habs.trans hcs) (sq_nonneg _)
      _ = ((∑ s : S, w0 s) / ((N : ℝ) ^ (2 * k - 1))) *
          ((∑ s : S, w0 s * (∑ v : ZMod N, A s v) ^ 2) / ((N : ℝ) ^ (2 * k + 1))) := by
          rw [mul_div_mul_comm]
      _ ≤ (1 + η) * cfzStage m ν w u (ℓ + 1) := by
          rw [hfac2]
          exact mul_le_mul_of_nonneg_right hfac1 hnn
  -- Step 3: Final stage bound `cfzStage (k - 1) ≤ 2 ^ (2 ^ (k - 1)) * η`.
  have htop_le : cfzStage m ν w u (k - 1) ≤ (2 : ℝ) ^ (2 ^ (k - 1)) * η := by
    unfold cfzStage
    have hflt : Finset.univ.filter (fun t : Fin (k - 1) ↦ t.val < k - 1) = Finset.univ := by
      ext t; simp
    have hfge : Finset.univ.filter (fun t : Fin (k - 1) ↦ k - 1 ≤ t.val) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact t.isLt
    simp_rw [hflt, hfge, Finset.prod_empty, mul_one]
    let Sm : Finset (Fin k → Bool) := cfzCubes m m (k - 1)
    have hSm_card : Sm.card = 2 ^ (k - 1) := by
      have htopm : Sm = Finset.univ.filter (fun ω : Fin k → Bool ↦ ω m = false) :=
        cfzCubes_top m m
      rw [htopm]
      let eSm : {ω : Fin k → Bool // ω m = false} ≃ (Fin (k - 1) → Bool) :=
        { toFun := fun ω t ↦ ω.val (dropEquiv m t).val
          invFun := fun g ↦
            ⟨fun i ↦ if h : i = m then false else g ((dropEquiv m).symm ⟨i, h⟩), by simp⟩
          left_inv := fun ⟨ω, hω⟩ ↦ by
            apply Subtype.ext; funext i
            by_cases hi : i = m
            · subst hi; simp [hω]
            · simp [hi]
          right_inv := fun g ↦ by funext t; simp [(dropEquiv m t).property] }
      rw [← Fintype.card_subtype, Fintype.card_congr eSm, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    -- Expand `∏ ω ∈ Sm, (ν(...) - 1)` over subsets `T ⊆ Sm`.
    have hexp : ∀ x : Fin k → Bool → ZMod N,
        (∏ ω ∈ Sm, (ν (apForm m (evalCube x ω)) - 1)) =
        ∑ T ∈ Sm.powerset,
          ((-1 : ℝ) ^ (Sm \ T).card) * (∏ ω ∈ T, ν (apForm m (evalCube x ω))) := by
      intro x
      have h1 : (∏ ω ∈ Sm, (ν (apForm m (evalCube x ω)) + (-1 : ℝ))) =
          ∑ T ∈ Sm.powerset,
            (∏ ω ∈ T, ν (apForm m (evalCube x ω))) * (∏ _ω ∈ Sm \ T, (-1 : ℝ)) :=
        Finset.prod_add (fun ω ↦ ν (apForm m (evalCube x ω))) (fun _ ↦ (-1 : ℝ)) Sm
      simp_rw [sub_eq_add_neg]
      rw [h1]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_const, mul_comm]
    have hsign_sum : ∑ T ∈ Sm.powerset, (-1 : ℝ) ^ (Sm \ T).card = 0 := by
      have h1 := Finset.prod_add (fun _ : Fin k → Bool ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) Sm
      have hne : Sm.Nonempty := Finset.card_pos.mp (by rw [hSm_card]; positivity)
      have hlhs : (∏ _ω ∈ Sm, ((1 : ℝ) + (-1 : ℝ))) = 0 := by
        simp only [add_neg_cancel, Finset.prod_const, zero_pow hne.card_pos.ne']
      rw [hlhs] at h1
      simpa only [Finset.prod_const_one, one_mul, Finset.prod_const] using h1.symm
    -- Each subset `T ⊆ Sm` has product average within `η` of `1`.
    have hT_bd : ∀ T ∈ Sm.powerset,
        |(∑ x : Fin k → Bool → ZMod N,
            (∏ ω ∈ T, ν (apForm m (evalCube x ω))) *
            (∏ t : Fin (k - 1),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
                W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω)))) /
            ((N : ℝ) ^ (2 * k)) - 1| ≤ η := by
      intro T hT
      have hTsub : T ⊆ Sm := Finset.mem_powerset.mp hT
      let wT : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} → ℝ := fun p ↦
        if p.val.1 = m then (if p.val.2 ∈ T then 1 else 0) else w p.val.1
      have hwT : ∀ p, 0 ≤ wT p ∧ wT p ≤ 1 := fun p ↦ by
        dsimp only [wT]
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · exact hw p.val.1
      have hprod_eq : ∀ x : Fin k → Bool → ZMod N,
          (∏ ω ∈ T, ν (apForm m (evalCube x ω))) *
            (∏ t : Fin (k - 1),
              ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
                W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω))) =
          ∏ p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false},
            (wT p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - wT p)) := by
        intro x
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦ p.val.1 = m)]
        congr 1
        · rw [← Finset.prod_filter_mul_prod_filter_not
            (Finset.univ.filter fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦
              p.val.1 = m) (fun p ↦ p.val.2 ∈ T)]
          have hnot : (∏ p ∈ (Finset.univ.filter
              (fun p : {p : Fin k × (Fin k → Bool) // p.2 p.1 = false} ↦ p.val.1 = m)).filter
              (fun p ↦ p.val.2 ∉ T),
              (wT p * ν (apForm p.val.1 (evalCube x p.val.2)) + (1 - wT p))) = 1 :=
            Finset.prod_eq_one fun p hp ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              simp [wT, hp.1, hp.2]
          rw [hnot, mul_one]
          refine Finset.prod_bij
            (fun ω hω ↦ ⟨(m, ω), (Finset.mem_filter.mp (hTsub hω)).2.1⟩)
            (fun ω hω ↦ by simp [hω])
            (fun ω₁ _ ω₂ _ h ↦ by simpa using congrArg (fun p ↦ p.val.2) h)
            (fun p hp ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨p.val.2, hp.2, Subtype.ext (Prod.ext hp.1.symm rfl)⟩)
            (fun ω hω ↦ by simp [wT, hω])
        · rw [Finset.prod_sigma']
          refine Finset.prod_bij
            (fun q hq ↦
              ⟨((dropEquiv m q.1).val, q.2),
                (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1⟩)
            (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dropEquiv m q.1).property⟩)
            (fun q₁ _ q₂ _ h ↦ by
              have h1 : q₁.1 = q₂.1 :=
                (dropEquiv m).injective (Subtype.ext (congrArg (fun p ↦ p.val.1) h))
              have h2 : q₁.2 = q₂.2 := congrArg (fun p ↦ p.val.2) h
              exact Sigma.ext h1 (heq_of_eq h2))
            (fun p hp ↦ by
              have hpm : p.val.1 ≠ m := (Finset.mem_filter.mp hp).2
              refine ⟨⟨(dropEquiv m).symm ⟨p.val.1, hpm⟩, p.val.2⟩, ?_, ?_⟩
              · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [cfzCubes_top]
                simpa using p.property
              · apply Subtype.ext
                refine Prod.ext ?_ rfl
                simp)
            (fun q _ ↦ by simp [wT, W, (dropEquiv m q.1).property])
      simp_rw [hprod_eq]
      exact abs_cube_prod_mix_sub_one_le hk hν wT hwT
    -- Combine expansion with `hsign_sum` and `hT_bd`.
    have hrew :
        (∑ x : Fin k → Bool → ZMod N,
          (∏ ω ∈ Sm, (ν (apForm m (evalCube x ω)) - 1)) *
          (∏ t : Fin (k - 1),
            ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
              W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω)))) /
          ((N : ℝ) ^ (2 * k)) =
        ∑ T ∈ Sm.powerset,
          ((-1 : ℝ) ^ (Sm \ T).card) *
            ((∑ x : Fin k → Bool → ZMod N,
              (∏ ω ∈ T, ν (apForm m (evalCube x ω))) *
              (∏ t : Fin (k - 1),
                ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
                  W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω)))) /
              ((N : ℝ) ^ (2 * k)) - 1) := by
      simp_rw [hexp, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_div]
      have hsub0 : ∑ T ∈ Sm.powerset, ((-1 : ℝ) ^ (Sm \ T).card) * (1 : ℝ) = 0 := by
        simpa using hsign_sum
      conv_lhs => rw [← sub_zero (∑ i ∈ Sm.powerset, _), ← hsub0]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hmul :
          (∑ x : Fin k → Bool → ZMod N,
            ((-1 : ℝ) ^ (Sm \ T).card) * (∏ ω ∈ T, ν (apForm m (evalCube x ω))) *
              (∏ t : Fin (k - 1),
                ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
                  W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω)))) =
          ((-1 : ℝ) ^ (Sm \ T).card) *
            ∑ x : Fin k → Bool → ZMod N,
              (∏ ω ∈ T, ν (apForm m (evalCube x ω))) *
              (∏ t : Fin (k - 1),
                ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
                  W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hmul, mul_div_assoc]
      ring
    change (∑ x : Fin k → Bool → ZMod N,
      (∏ ω ∈ Sm, (ν (apForm m (evalCube x ω)) - 1)) *
      (∏ t : Fin (k - 1),
        ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
          W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω)))) /
      ((N : ℝ) ^ (2 * k)) ≤ _
    rw [hrew]
    let term : Finset (Fin k → Bool) → ℝ := fun T ↦
      ((-1 : ℝ) ^ (Sm \ T).card) *
        ((∑ x : Fin k → Bool → ZMod N,
          (∏ ω ∈ T, ν (apForm m (evalCube x ω))) *
          (∏ t : Fin (k - 1),
            ∏ ω ∈ cfzCubes m (dropEquiv m t).val (k - 1),
              W (dropEquiv m t).val (apForm (dropEquiv m t).val (evalCube x ω)))) /
          ((N : ℝ) ^ (2 * k)) - 1)
    calc ∑ T ∈ Sm.powerset, term T
      ≤ |∑ T ∈ Sm.powerset, term T| := le_abs_self _
      _ ≤ ∑ T ∈ Sm.powerset, |term T| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ Sm.powerset, η := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          dsimp only [term]
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hT_bd T hT
      _ = (2 : ℝ) ^ (2 ^ (k - 1)) * η := by
          rw [Finset.sum_const, Finset.card_powerset, hSm_card, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
  -- Step 4: Chain `(cfzStage ℓ)^2 ≤ 2 * cfzStage (ℓ + 1)` inductively.
  have hchain : ∀ r : ℕ, r ≤ k - 1 →
      |cfzStage m ν w u (k - 1 - r)| ^ (2 ^ r) ≤
        (2 : ℝ) ^ (2 ^ r - 1) * cfzStage m ν w u (k - 1) := by
    intro r hr
    induction r with
    | zero =>
      have hnn : 0 ≤ cfzStage m ν w u (k - 1) := (hstep (k - 2) (by omega)).2 |> fun h ↦ by
        have heq : k - 2 + 1 = k - 1 := by omega
        rwa [heq] at h
      simp [abs_of_nonneg hnn]
    | succ r ih =>
      have hlt : k - 1 - (r + 1) < k - 1 := by omega
      have hidx : k - 1 - (r + 1) + 1 = k - 1 - r := by omega
      have hst := hstep (k - 1 - (r + 1)) hlt
      rw [hidx] at hst
      have h2 : (cfzStage m ν w u (k - 1 - (r + 1))) ^ 2 ≤ 2 * cfzStage m ν w u (k - 1 - r) :=
        hst.1.trans (mul_le_mul_of_nonneg_right (by linarith) hst.2)
      have hpow_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      calc |cfzStage m ν w u (k - 1 - (r + 1))| ^ (2 ^ (r + 1))
        = (|cfzStage m ν w u (k - 1 - (r + 1))| ^ 2) ^ (2 ^ r) := by rw [hpow_eq, pow_mul]
        _ = ((cfzStage m ν w u (k - 1 - (r + 1))) ^ 2) ^ (2 ^ r) := by rw [sq_abs]
        _ ≤ (2 * cfzStage m ν w u (k - 1 - r)) ^ (2 ^ r) :=
            pow_le_pow_left₀ (sq_nonneg _) h2 _
        _ = (2 : ℝ) ^ (2 ^ r) * |cfzStage m ν w u (k - 1 - r)| ^ (2 ^ r) := by
            rw [mul_pow, abs_of_nonneg hst.2]
        _ ≤ (2 : ℝ) ^ (2 ^ r) * ((2 : ℝ) ^ (2 ^ r - 1) * cfzStage m ν w u (k - 1)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = (2 : ℝ) ^ (2 ^ (r + 1) - 1) * cfzStage m ν w u (k - 1) := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            have hge1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
            rw [pow_succ']
            omega
  have hfinal := hchain (k - 1) le_rfl
  simp only [Nat.sub_self] at hfinal
  rw [hstage0]
  calc |cfzStage m ν w u 0| ^ (2 ^ (k - 1))
    ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1) * cfzStage m ν w u (k - 1) := hfinal
    _ ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1) * ((2 : ℝ) ^ (2 ^ (k - 1)) * η) :=
        mul_le_mul_of_nonneg_left htop_le (by positivity)
    _ ≤ (2 : ℝ) ^ (2 ^ (k - 1)) * ((2 : ℝ) ^ (2 ^ (k - 1)) * η) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hη0)
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ = 4 ^ (2 ^ (k - 1)) * η := by
        rw [← mul_assoc, ← mul_pow]; norm_num

end Dynamics
