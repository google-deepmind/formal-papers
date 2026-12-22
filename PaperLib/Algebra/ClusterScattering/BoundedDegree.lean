module

public import PaperLib.Algebra.ClusterScattering.ScatteringDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant Initial-Wall Crossing and Bounded-`n_k` Property

For a canonical consistent formal cluster scattering diagram `D = canonicalDiagram hB₀ hU L`
associated to a unimodular skew-symmetrizable matrix `(B₀, d)` and any mutation index `k : I`,
this module establishes two key structural properties:

1. **Constant initial-wall crossing across `e_k^⊥`** (`diagram_initWall_eq`):
   Via the algebra restriction `restrictEkAlgHom` to the `e_k`-ray, across *every* adjacent pair
   `Adjacent (primVecs I L) d (Pi.single k 1) σ₁ σ₂` (`1 ≤ L`), the wall-crossing element equals
   `initWallElem hB₀ hU L k`. Moreover `D.eval σ₁ ≠ D.eval σ₂` whenever `σ₁, σ₂` lie on opposite
   sides of `e_k^⊥`.
2. **Bounded-`n_k` theorem** (`canonicalDiagram_mem_boundedPos`, `canonicalDiagram_mem_boundedNeg`):
   For every `L ≥ 1`:
   - On `H_{e_k}^+`, `D.eval σ ∈ boundedPosSubgroup hB₀ hU k`, and every wall `a ≠ e_k` failing
     `boundedPosPred B₀ k a` has trivial crossing (`1`) in `H_{e_k}^+`.
   - On `H_{e_k}^-`, `(initWallElem hB₀ hU L k)⁻¹ * D.eval σ ∈ boundedNegSubgroup hB₀ hU k`, and
     every wall `a ≠ e_k` failing `boundedNegPred B₀ k a` has trivial crossing (`1`) in `H_{e_k}^-`.

## Main declarations

- `TauCeti.restrictEkAlgHom`, `TauCeti.restrictEkLie`, `TauCeti.restrictEkHom`,
  `TauCeti.logMap_restrictEkHom`, `TauCeti.restrictEkHom_eq_self_of_mem_raySubgroup_single`,
  `TauCeti.restrictEkHom_eq_one_of_mem_raySubgroup_ne`,
  `TauCeti.restrictEkHom_eval_eq_of_same_sign`, `TauCeti.restrictEkHom_eval_pos`,
  `TauCeti.restrictEkHom_eval_neg`: projection onto the `e_k`-ray subalgebra, Lie subalgebra,
  and scattering subgroup.
- `TauCeti.diagram_initWall_eq`, `TauCeti.diagram_eval_ne_of_ek_sign_ne`: constant initial-wall
  crossing `initWallElem hB₀ hU L k` across `e_k^⊥` and chamber separation across `e_k^⊥`.
- `TauCeti.exists_adjacent_posChamber_single`, `TauCeti.boundedPosPred_smul_iff`,
  `TauCeti.boundedNegPred_smul_iff`, `TauCeti.raySubgroup_le_boundedPosSubgroup`,
  `TauCeti.raySubgroup_le_boundedNegSubgroup`, `TauCeti.eq_one_of_mem_ray_and_boundedPos`,
  `TauCeti.eq_one_of_mem_ray_and_boundedNeg`, `TauCeti.liftSection_mem_boundedPosSubgroup`,
  `TauCeti.liftSection_mem_boundedNegSubgroup`: bounded-coordinate scaling and subgroup helpers.
- `TauCeti.canonicalDiagram_bounded_pair`, `TauCeti.canonicalDiagram_mem_boundedPos`,
  `TauCeti.canonicalDiagram_mem_boundedNeg`,
  `TauCeti.canonicalDiagram_wall_eq_one_of_not_boundedPos`,
  `TauCeti.canonicalDiagram_wall_eq_one_of_not_boundedNeg`: bounded-`n_k` half-space invariants
  and vanishing of non-bounded wall crossings.
-/

@[expose] public section

namespace TauCeti

section BoundedDegreeSection

/-! ### 1. Restriction to the `e_k`-Ray and Constant Initial-Wall Crossing -/

/-- Algebra endomorphism of `TruncOp1 B₀ L` keeping only multi-indices supported on `{k}`. -/
def restrictEkAlgHom {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (L : ℕ) (k : I) :
    TruncOp1 B₀ L →ₐ[ℚ] TruncOp1 B₀ L where
  toFun A :=
    ⟨fun n m ↦ if ∀ i, i ≠ k → n i = 0 then A.toFun n m else 0,
      fun n m h ↦ by simp [A.zero_of_gt n m h]⟩
  map_one' := by
    ext n m
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hk : ∀ i, i ≠ k → n i = 0 <;> simp [hn, hk]
  map_mul' A B := by
    ext n m
    dsimp only
    by_cases hL : expDeg n ≤ L
    · by_cases hk : ∀ i, i ≠ k → n i = 0
      · simp only [TruncOp1.mul_apply, hL, eq_true hk, ↓reduceIte]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have han : a ≤ n := mem_boxFinset.mp ha
        have hak : ∀ i, i ≠ k → a i = 0 := fun i hi ↦
          Nat.le_zero.mp (le_trans (han i) (Nat.le_zero.mpr (hk i hi)))
        have hnak : ∀ i, i ≠ k → (n - a) i = 0 := fun i hi ↦ by
          simp [hk i hi]
        simp only [eq_true hak, eq_true hnak, ↓reduceIte]
      · simp only [TruncOp1.mul_apply, hL, eq_false hk, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have han : a ≤ n := mem_boxFinset.mp ha
        by_cases hak : ∀ i, i ≠ k → a i = 0
        · have hnak : ¬ ∀ i, i ≠ k → (n - a) i = 0 := by
            intro h
            apply hk
            intro i hi
            have h1 := hak i hi
            have h2 := h i hi
            simp only [Pi.sub_apply] at h2
            have h3 := han i
            omega
          simp only [eq_false hnak, ↓reduceIte, mul_zero]
        · simp only [eq_false hak, ↓reduceIte, zero_mul]
    · simp only [TruncOp1.mul_apply, hL, ↓reduceIte, ite_self]
  map_zero' := by ext n m; simp
  map_add' A B := by
    ext n m
    dsimp only
    by_cases hk : ∀ i, i ≠ k → n i = 0
    · simp only [TruncOp1.add_apply, eq_true hk, ↓reduceIte]
    · simp only [TruncOp1.add_apply, eq_false hk, ↓reduceIte, add_zero]
  commutes' q := by
    ext n m
    change (if ∀ i, i ≠ k → n i = 0 then (q • (1 : TruncOp1 B₀ L)).toFun n m else 0) =
      (q • (1 : TruncOp1 B₀ L)).toFun n m
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hk : ∀ i, i ≠ k → n i = 0 <;> simp [hn, hk]

/-- Coefficient evaluation of `restrictEkAlgHom B₀ L k A`. -/
@[simp] theorem restrictEkAlgHom_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (k : I) (A : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (restrictEkAlgHom B₀ L k A).toFun n m =
      if ∀ i, i ≠ k → n i = 0 then A.toFun n m else 0 := rfl

/-- Lie-algebra projection keeping only coefficients supported on `{k}`. -/
def restrictEkLie {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (k : I)
    (X : ScatteringLie I L) : ScatteringLie I L where
  coeff n := if ∀ i, i ≠ k → n i = 0 then X.coeff n else 0
  coeff_zero := by simp [X.coeff_zero]
  zero_of_gt n h := by simp [X.zero_of_gt n h]

/-- Coefficient evaluation of `restrictEkLie L k X`. -/
@[simp] theorem restrictEkLie_coeff {I : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} (k : I) (X : ScatteringLie I L) (n : I → ℕ) :
    (restrictEkLie L k X).coeff n = if ∀ i, i ≠ k → n i = 0 then X.coeff n else 0 := rfl

/-- `restrictEkAlgHom` intertwines `lieOp` with `restrictEkLie`. -/
theorem restrictEkAlgHom_lieOp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (k : I) (X : ScatteringLie I L) :
    restrictEkAlgHom B₀ L k (lieOp B₀ d L X) = lieOp B₀ d L (restrictEkLie L k X) := by
  ext n m
  by_cases hk : ∀ i, i ≠ k → n i = 0 <;> simp [hk]

/-- `restrictEkAlgHom` commutes with the truncated exponential `TruncOp1.exp`. -/
theorem restrictEkAlgHom_exp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (k : I) (A : TruncOp1 B₀ L) :
    restrictEkAlgHom B₀ L k (TruncOp1.exp A) = TruncOp1.exp (restrictEkAlgHom B₀ L k A) := by
  rw [TruncOp1.exp_def, TruncOp1.exp_def, ← Polynomial.aeval_algHom_apply]

/-- Group endomorphism of `ScatteringGroup B₀ d L` projecting onto the `e_k`-ray subgroup. -/
noncomputable def restrictEkHom {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I) :
    ScatteringGroup B₀ d L →* ScatteringGroup B₀ d L where
  toFun g := expMap hB₀ hU (restrictEkLie L k (logMap g))
  map_one' := by
    rw [logMap_one hB₀ hU]
    have h0 : restrictEkLie L k (0 : ScatteringLie I L) = 0 := by ext n; simp
    rw [h0, expMap_zero]
  map_mul' g₁ g₂ := by
    apply ScatteringGroup.ext
    have hop : ∀ g : ScatteringGroup B₀ d L,
        (expMap hB₀ hU (restrictEkLie L k (logMap g))).op = restrictEkAlgHom B₀ L k g.op := by
      intro g
      rw [expMap_op, ← restrictEkAlgHom_lieOp, ← restrictEkAlgHom_exp, lieOp_logMap hB₀ hU,
        TruncOp1.exp_log g.map_zero]
    rw [hop (g₁ * g₂), ScatteringGroup.mul_op, ScatteringGroup.mul_op, map_mul, hop g₁, hop g₂]

/-- `logMap` intertwines `restrictEkHom` with `restrictEkLie`. -/
theorem logMap_restrictEkHom {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I)
    (g : ScatteringGroup B₀ d L) :
    logMap (restrictEkHom hB₀ hU L k g) = restrictEkLie L k (logMap g) :=
  logMap_expMap hB₀ hU _

/-- `restrictEkHom` fixes every element of the `e_k`-ray subgroup. -/
theorem restrictEkHom_eq_self_of_mem_raySubgroup_single {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {g : ScatteringGroup B₀ d L} (hg : g ∈ raySubgroup hB₀ hU (Pi.single k 1)) :
    restrictEkHom hB₀ hU L k g = g := by
  have hlog : logMap (restrictEkHom hB₀ hU L k g) = logMap g := by
    rw [logMap_restrictEkHom]
    ext n
    rw [restrictEkLie_coeff]
    split_ifs with hk
    · rfl
    · symm
      by_contra hnz
      obtain ⟨r, rfl⟩ := hg n hnz
      exact hk fun i hi ↦ by simp [Pi.single_eq_of_ne hi]
  rw [← expMap_logMap hB₀ hU (restrictEkHom hB₀ hU L k g), hlog, expMap_logMap hB₀ hU]

/-- `restrictEkHom` kills `raySubgroup hB₀ hU a` for any primitive wall `a ≠ Pi.single k 1`. -/
theorem restrictEkHom_eq_one_of_mem_raySubgroup_ne {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {a : I → ℕ} (ha : IsPrimVec a) (hne : a ≠ Pi.single k 1)
    {g : ScatteringGroup B₀ d L} (hg : g ∈ raySubgroup hB₀ hU a) :
    restrictEkHom hB₀ hU L k g = 1 := by
  have hlog : logMap (restrictEkHom hB₀ hU L k g) = 0 := by
    rw [logMap_restrictEkHom]
    ext n
    rw [restrictEkLie_coeff, ScatteringLie.zero_coeff]
    split_ifs with hk
    · by_contra hnz
      obtain ⟨r, rfl⟩ := hg n hnz
      have hr : r ≠ 0 := by
        intro hr0; rw [hr0, zero_smul] at hnz; exact hnz (logMap g).coeff_zero
      have ha0 : ∀ i, i ≠ k → a i = 0 := fun i hi ↦ by
        have h := hk i hi
        simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h
        exact h.resolve_left hr
      have heq : 1 • a = a k • (Pi.single k 1 : I → ℕ) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi, ha0 i hi]
      exact hne (primVec_unique ha (isPrimVec_single k) le_rfl heq).1
    · rfl
  rw [← expMap_logMap hB₀ hU (restrictEkHom hB₀ hU L k g), hlog, expMap_zero]

private theorem inCone_single_of_sign {I : Type*} [Fintype I] [DecidableEq I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {k : I} (hek : (Pi.single k 1 : I → ℕ) ∈ A)
    (s : Bool) {σ : Chamber A d} (hs : σ.sign (Pi.single k 1) = s) :
    InCone A d {if s then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1)} σ := by
  obtain ⟨q, hq⟩ := exists_point_inChamber σ
  refine ⟨q, hq, fun c hc ↦ ?_⟩
  rw [Finset.mem_singleton.mp hc]
  have hqk := hq (Pi.single k 1) hek
  rw [hs] at hqk
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hqk ⊢
    rw [weightedDotQ_neg_left]; exact neg_pos.mpr hqk
  · simp only [↓reduceIte] at hqk ⊢; exact hqk

private theorem sign_single_of_inCone {I : Type*} [Fintype I] [DecidableEq I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {k : I} (hek : (Pi.single k 1 : I → ℕ) ∈ A)
    (s : Bool) {σ : Chamber A d}
    (hσ : InCone A d {if s then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1)} σ) :
    σ.sign (Pi.single k 1) = s := by
  obtain ⟨q, hq, hc⟩ := hσ
  have hc0 := hc _ (Finset.mem_singleton_self _)
  have hqk := hq (Pi.single k 1) hek
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, weightedDotQ_neg_left] at hc0
    cases hs : σ.sign (Pi.single k 1)
    · rfl
    · rw [hs] at hqk; simp only [↓reduceIte] at hqk
      change 0 < weightedDotQ d (toRatVec (Pi.single k 1)) q at hqk
      linarith
  · simp only [↓reduceIte] at hc0
    cases hs : σ.sign (Pi.single k 1)
    · rw [hs] at hqk; simp only [Bool.false_eq_true, ↓reduceIte] at hqk
      change weightedDotQ d (toRatVec (Pi.single k 1)) q < 0 at hqk
      linarith
    · rfl

/-- For `1 ≤ L`, `restrictEkHom (D.eval σ)` depends only on the sign of `σ` along `e_k`. -/
theorem restrictEkHom_eval_eq_of_same_sign {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) (hL : 1 ≤ L) (k : I)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hsign : σ₁.sign (Pi.single k 1) = σ₂.sign (Pi.single k 1)) :
    restrictEkHom hB₀ hU L k (D.eval σ₁) = restrictEkHom hB₀ hU L k (D.eval σ₂) := by
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  set s := σ₁.sign (Pi.single k 1)
  obtain ⟨p, -, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
    (inCone_single_of_sign hek s rfl) (inCone_single_of_sign hek s hsign.symm)
  have hwalk : ∀ {x y : Chamber (primVecs I L) d}
      (q : ChamberPath (primVecs I L) d
        {if s then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1)} x y),
      restrictEkHom hB₀ hU L k (D.eval x) = restrictEkHom hB₀ hU L k (D.eval y) := by
    intro x y q
    induction q with
    | nil _ _ => rfl
    | cons h₁ hadj rest ih =>
      rename_i τ₁ τ₂ _ a
      have hs1 := sign_single_of_inCone hek s h₁
      have hs2 := sign_single_of_inCone hek s rest.start_inCone
      have hane : a ≠ Pi.single k 1 := by
        rintro rfl
        rcases hadj with h | h
        · rw [h.2.1] at hs1; rw [h.2.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
        · rw [h.2.2.1] at hs1; rw [h.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
      have hkill : restrictEkHom hB₀ hU L k ((D.eval τ₁)⁻¹ * D.eval τ₂) = 1 :=
        restrictEkHom_eq_one_of_mem_raySubgroup_ne hB₀ hU k
          (primVecs_isPrimVec a (adjacentSymm_mem hadj)) hane (D.wall_mem_symm hadj)
      rw [map_mul, map_inv, inv_mul_eq_one] at hkill
      exact hkill.trans ih
  exact hwalk p

/-- For `1 ≤ L`, `restrictEkHom` kills `D.eval σ` on the positive half-space `H_{e_k}^+`. -/
theorem restrictEkHom_eval_pos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) (hL : 1 ≤ L) (k : I)
    {σ : Chamber (primVecs I L) d} (hsign : σ.sign (Pi.single k 1) = true) :
    restrictEkHom hB₀ hU L k (D.eval σ) = 1 := by
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  have hpos : (posChamber (primVecs I L) d hB₀.pos primVecs_ne_zero).sign (Pi.single k 1) = true :=
    posChamber_sign hB₀.pos primVecs_ne_zero hek
  rw [restrictEkHom_eval_eq_of_same_sign D hL k (hsign.trans hpos.symm), D.eval_pos, map_one]

/-- Across every pair of chambers adjacent across the coordinate wall `e_k^⊥` (`1 ≤ L`),
the wall-crossing element of any consistent scattering diagram equals `initWallElem hB₀ hU L k`. -/
theorem diagram_initWall_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) (hL : 1 ≤ L) (k : I)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hadj : Adjacent (primVecs I L) d (Pi.single k 1) σ₁ σ₂) :
    (D.eval σ₁)⁻¹ * D.eval σ₂ = initWallElem hB₀ hU L k := by
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  obtain ⟨τ₁, τ₂, hnn⟩ := exists_nearNeg hB₀ primVecs_isPrimVec hek
  have h1 := restrictEkHom_eval_eq_of_same_sign D hL k (hadj.2.1.trans hnn.1.2.1.symm)
  have h2 := restrictEkHom_eval_eq_of_same_sign D hL k (hadj.2.2.1.trans hnn.1.2.2.1.symm)
  calc (D.eval σ₁)⁻¹ * D.eval σ₂
      = restrictEkHom hB₀ hU L k ((D.eval σ₁)⁻¹ * D.eval σ₂) :=
        (restrictEkHom_eq_self_of_mem_raySubgroup_single hB₀ hU k (D.wall_mem hadj)).symm
    _ = (restrictEkHom hB₀ hU L k (D.eval σ₁))⁻¹ * restrictEkHom hB₀ hU L k (D.eval σ₂) := by
        rw [map_mul, map_inv]
    _ = (restrictEkHom hB₀ hU L k (D.eval τ₁))⁻¹ * restrictEkHom hB₀ hU L k (D.eval τ₂) := by
        rw [h1, h2]
    _ = restrictEkHom hB₀ hU L k ((D.eval τ₁)⁻¹ * D.eval τ₂) := by rw [map_mul, map_inv]
    _ = restrictEkHom hB₀ hU L k (initWallElem hB₀ hU L k) := by rw [D.incoming_init hnn]
    _ = initWallElem hB₀ hU L k :=
        restrictEkHom_eq_self_of_mem_raySubgroup_single hB₀ hU k
          (initWallElem_mem_raySubgroup hB₀ hU L k)

/-- For `1 ≤ L`, `restrictEkHom` maps `D.eval σ` to `initWallElem` on `H_{e_k}^-`. -/
theorem restrictEkHom_eval_neg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) (hL : 1 ≤ L) (k : I)
    {σ : Chamber (primVecs I L) d} (hsign : σ.sign (Pi.single k 1) = false) :
    restrictEkHom hB₀ hU L k (D.eval σ) = initWallElem hB₀ hU L k := by
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  obtain ⟨τ₁, τ₂, hnn⟩ := exists_nearNeg hB₀ primVecs_isPrimVec hek
  rw [restrictEkHom_eval_eq_of_same_sign D hL k (hsign.trans hnn.1.2.2.1.symm)]
  have hmul : D.eval τ₂ = D.eval τ₁ * ((D.eval τ₁)⁻¹ * D.eval τ₂) := by group
  rw [hmul, map_mul, restrictEkHom_eval_pos D hL k hnn.1.2.1, one_mul, D.incoming_init hnn]
  exact restrictEkHom_eq_self_of_mem_raySubgroup_single hB₀ hU k
    (initWallElem_mem_raySubgroup hB₀ hU L k)

/-- For `1 ≤ L`, `D.eval` separates any two chambers on opposite sides of `e_k^⊥`. -/
theorem diagram_eval_ne_of_ek_sign_ne {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) (hL : 1 ≤ L) (k : I)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hne : σ₁.sign (Pi.single k 1) ≠ σ₂.sign (Pi.single k 1)) :
    D.eval σ₁ ≠ D.eval σ₂ := by
  intro heq
  have hmap := congrArg (restrictEkHom hB₀ hU L k) heq
  cases h1 : σ₁.sign (Pi.single k 1) <;> cases h2 : σ₂.sign (Pi.single k 1)
  · exact hne (h1.trans h2.symm)
  · rw [restrictEkHom_eval_neg D hL k h1, restrictEkHom_eval_pos D hL k h2] at hmap
    exact initWallElem_ne_one hB₀ hU hL k hmap
  · rw [restrictEkHom_eval_pos D hL k h1, restrictEkHom_eval_neg D hL k h2] at hmap
    exact initWallElem_ne_one hB₀ hU hL k hmap.symm
  · exact hne (h1.trans h2.symm)

/-! ### 2. Auxiliary Subgroup and Half-Space Lemmas for Bounded-`n_k` -/

/-- For `1 ≤ L` and `∀ i, 0 < d i`, `posChamber` has an adjacent chamber across `e_k^⊥`. -/
theorem exists_adjacent_posChamber_single {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i, 0 < d i) {L : ℕ} (hL : 1 ≤ L) (k : I) :
    ∃ σ₂ : Chamber (primVecs I L) d,
      Adjacent (primVecs I L) d (Pi.single k 1)
        (posChamber (primVecs I L) d hd primVecs_ne_zero) σ₂ := by
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  let q₀ : I → ℚ := fun i ↦ if i = k then 0 else 1
  have hq0_ek : dotQ d (Pi.single k 1) q₀ = 0 := by
    simp only [dotQ_def, q₀]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = k <;> simp [hi]
  have hq0_pos : ∀ a ∈ primVecs I L, a ≠ Pi.single k 1 → 0 < dotQ d a q₀ := by
    intro a ha hne
    have hex : ∃ j, j ≠ k ∧ a j ≠ 0 := by
      by_contra h
      push Not at h
      have ha_prim := primVecs_isPrimVec a ha
      have hak : 1 ≤ a k := by
        by_contra hlt
        have hak0 : a k = 0 := by omega
        exact ha_prim.1 (funext fun i ↦ if hi : i = k then hi ▸ hak0 else h i hi)
      have heq : 1 • a = a k • (Pi.single k 1 : I → ℕ) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi, h i hi]
      exact hne (primVec_unique ha_prim (primVecs_isPrimVec _ hek) le_rfl heq).1
    obtain ⟨j, hjk, haj⟩ := hex
    simp only [dotQ_def, q₀]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hi : i = k
      · simp [hi]
      · simp only [hi, ↓reduceIte, mul_one]
        exact mul_nonneg (by exact_mod_cast (hd i).le) (Nat.cast_nonneg _)
    · simp only [hjk, ↓reduceIte, mul_one]
      exact mul_pos (Int.cast_pos.mpr (hd j)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero haj))
  obtain ⟨σ₁, σ₂, hadj, _, _, hsig1⟩ := exists_adjacent_of_wall_point (C := ∅) hd hek
    (primVecs_ne_zero _ hek) (fun _ h ↦ absurd h (Finset.notMem_empty _)) hq0_ek
    (fun b hb hne ↦ (hq0_pos b hb hne).ne')
  have hσ1 : σ₁ = posChamber (primVecs I L) d hd primVecs_ne_zero := by
    ext b hb
    rw [posChamber_sign hd primVecs_ne_zero hb]
    by_cases hbk : b = Pi.single k 1
    · subst hbk; exact hadj.2.1
    · rw [hsig1 b hb hbk]; simp [hq0_pos b hb hbk]
  exact ⟨σ₂, hσ1 ▸ hadj⟩

/-- `boundedPosPred B₀ k` is invariant under scaling by any natural number `r ≥ 1`. -/
theorem boundedPosPred_smul_iff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {k : I}
    {a : I → ℕ} {r : ℕ} (hr : 1 ≤ r) :
    boundedPosPred B₀ k (r • a) ↔ boundedPosPred B₀ k a := by
  rw [boundedPosPred_def, boundedPosPred_def]
  have hrpos : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr (by omega)
  have hsum : ∑ j : I, (B₀ k j)⁻ * (((r • a) j : ℕ) : ℤ) =
      (r : ℤ) * ∑ j : I, (B₀ k j)⁻ * (a j : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; ring
  have hleft : (((r • a) k : ℕ) : ℤ) = (r : ℤ) * (a k : ℤ) := by
    simp [Pi.smul_apply]
  rw [hleft, hsum]
  exact mul_le_mul_iff_right₀ hrpos

/-- `boundedNegPred B₀ k` is invariant under scaling by any natural number `r ≥ 1`. -/
theorem boundedNegPred_smul_iff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {k : I}
    {a : I → ℕ} {r : ℕ} (hr : 1 ≤ r) :
    boundedNegPred B₀ k (r • a) ↔ boundedNegPred B₀ k a := by
  rw [boundedNegPred_def, boundedNegPred_def]
  have hrpos : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr (by omega)
  have hsum : ∑ j : I, (B₀ k j)⁺ * (((r • a) j : ℕ) : ℤ) =
      (r : ℤ) * ∑ j : I, (B₀ k j)⁺ * (a j : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; ring
  have hleft : (((r • a) k : ℕ) : ℤ) = (r : ℤ) * (a k : ℤ) := by
    simp [Pi.smul_apply]
  rw [hleft, hsum]
  exact mul_le_mul_iff_right₀ hrpos

/-- Any ray satisfying `boundedPosPred B₀ k a` lies inside `boundedPosSubgroup`. -/
theorem raySubgroup_le_boundedPosSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {a : I → ℕ} (ha : boundedPosPred B₀ k a) :
    raySubgroup (L := L) hB₀ hU a ≤ boundedPosSubgroup (L := L) hB₀ hU k := by
  intro g hg n hne
  obtain ⟨r, rfl⟩ := hg n hne
  by_cases hr : r = 0
  · subst hr; rw [zero_smul] at hne; exact absurd (logMap g).coeff_zero hne
  · exact (boundedPosPred_smul_iff (Nat.pos_of_ne_zero hr)).mpr ha

/-- Any ray satisfying `boundedNegPred B₀ k a` lies inside `boundedNegSubgroup`. -/
theorem raySubgroup_le_boundedNegSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {a : I → ℕ} (ha : boundedNegPred B₀ k a) :
    raySubgroup (L := L) hB₀ hU a ≤ boundedNegSubgroup (L := L) hB₀ hU k := by
  intro g hg n hne
  obtain ⟨r, rfl⟩ := hg n hne
  by_cases hr : r = 0
  · subst hr; rw [zero_smul] at hne; exact absurd (logMap g).coeff_zero hne
  · exact (boundedNegPred_smul_iff (Nat.pos_of_ne_zero hr)).mpr ha

/-- An element of `boundedPosSubgroup` lying in a non-`boundedPosPred` ray is `1`. -/
theorem eq_one_of_mem_ray_and_boundedPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {a : I → ℕ} (hna : ¬ boundedPosPred B₀ k a) {g : ScatteringGroup B₀ d L}
    (hray : g ∈ raySubgroup hB₀ hU a) (hb : g ∈ boundedPosSubgroup hB₀ hU k) :
    g = 1 := by
  have hlog : logMap g = 0 := by
    ext n
    by_contra hne
    obtain ⟨r, rfl⟩ := hray n hne
    have hr : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
      hne (by rw [hr0, zero_smul]; exact (logMap g).coeff_zero)
    exact hna ((boundedPosPred_smul_iff hr).mp (hb (r • a) hne))
  rw [← expMap_logMap hB₀ hU g, hlog, expMap_zero]

/-- An element of `boundedNegSubgroup` lying in a non-`boundedNegPred` ray is `1`. -/
theorem eq_one_of_mem_ray_and_boundedNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {a : I → ℕ} (hna : ¬ boundedNegPred B₀ k a) {g : ScatteringGroup B₀ d L}
    (hray : g ∈ raySubgroup hB₀ hU a) (hb : g ∈ boundedNegSubgroup hB₀ hU k) :
    g = 1 := by
  have hlog : logMap g = 0 := by
    ext n
    by_contra hne
    obtain ⟨r, rfl⟩ := hray n hne
    have hr : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
      hne (by rw [hr0, zero_smul]; exact (logMap g).coeff_zero)
    exact hna ((boundedNegPred_smul_iff hr).mp (hb (r • a) hne))
  rw [← expMap_logMap hB₀ hU g, hlog, expMap_zero]

/-- The canonical section `liftSection` preserves membership in `boundedPosSubgroup`. -/
theorem liftSection_mem_boundedPosSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {g : ScatteringGroup B₀ d L} (hg : g ∈ boundedPosSubgroup hB₀ hU k) :
    liftSection hB₀ hU g ∈ boundedPosSubgroup hB₀ hU k := by
  intro n hne
  rw [logMap_liftSection, liftLie_coeff] at hne
  exact hg n hne

/-- The canonical section `liftSection` preserves membership in `boundedNegSubgroup`. -/
theorem liftSection_mem_boundedNegSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    {g : ScatteringGroup B₀ d L} (hg : g ∈ boundedNegSubgroup hB₀ hU k) :
    liftSection hB₀ hU g ∈ boundedNegSubgroup hB₀ hU k := by
  intro n hne
  rw [logMap_liftSection, liftLie_coeff] at hne
  exact hg n hne

private theorem not_single_of_not_boundedPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {a₀ : I → ℕ}
    (hne : a₀ ≠ Pi.single k 1) (hnb : ¬ boundedPosPred B₀ k a₀) :
    ∀ j : I, a₀ ≠ Pi.single j 1 := by
  intro j h
  by_cases hjk : j = k
  · subst hjk; exact hne h
  · exact hnb (h ▸ single_boundedPosPred_of_ne B₀ hjk)

private theorem not_single_of_not_boundedNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} {a₀ : I → ℕ}
    (hne : a₀ ≠ Pi.single k 1) (hnb : ¬ boundedNegPred B₀ k a₀) :
    ∀ j : I, a₀ ≠ Pi.single j 1 := by
  intro j h
  by_cases hjk : j = k
  · subst hjk; exact hne h
  · exact hnb (h ▸ single_boundedNegPred_of_ne B₀ hjk)

private theorem dotQ_single_neg_pStarQ {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) (k : I) (a : I → ℕ) :
    dotQ d (Pi.single k 1) (-pStarQ B₀ (toRatVec a)) =
      (d k : ℚ) * (-pStar B₀ (toIntVec a) k : ℚ) := by
  have hrat : toRatVec a = fun i ↦ (toIntVec a i : ℚ) := by
    ext i; simp [toRatVec_apply, toIntVec_apply]
  rw [dotQ_eq_weightedDotQ, weightedDotQ_def, hrat, pStarQ_intCast]
  rw [Finset.sum_eq_single k]
  · simp [toRatVec_apply]
  · intro i _ hik; simp [toRatVec_apply, hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem inCone_two_of_signs {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {a₁ a₂ : I → ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (s₁ s₂ : Bool) {σ : Chamber A d} (h₁ : σ.sign a₁ = s₁) (h₂ : σ.sign a₂ = s₂) :
    InCone A d {if s₁ then toRatVec a₁ else -toRatVec a₁,
      if s₂ then toRatVec a₂ else -toRatVec a₂} σ := by
  classical
  obtain ⟨q, hq⟩ := exists_point_inChamber σ
  refine ⟨q, hq, fun c hc ↦ ?_⟩
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · have hq1 := hq a₁ ha₁; rw [h₁] at hq1
    cases s₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq1 ⊢
      rw [weightedDotQ_neg_left]; exact neg_pos.mpr hq1
    · simp only [↓reduceIte] at hq1 ⊢; exact hq1
  · rw [Finset.mem_singleton.mp hc']
    have hq2 := hq a₂ ha₂; rw [h₂] at hq2
    cases s₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq2 ⊢
      rw [weightedDotQ_neg_left]; exact neg_pos.mpr hq2
    · simp only [↓reduceIte] at hq2 ⊢; exact hq2

private theorem signs_of_inCone_two {I : Type*} [Fintype I]
    {A : Finset (I → ℕ)} {d : I → ℤ} {a₁ a₂ : I → ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (s₁ s₂ : Bool) {σ : Chamber A d}
    (hσ : InCone A d {if s₁ then toRatVec a₁ else -toRatVec a₁,
      if s₂ then toRatVec a₂ else -toRatVec a₂} σ) :
    σ.sign a₁ = s₁ ∧ σ.sign a₂ = s₂ := by
  classical
  obtain ⟨q, hq, hc⟩ := hσ
  have check : ∀ (a : I → ℕ) (ha : a ∈ A) (s : Bool),
      0 < weightedDotQ d (if s then toRatVec a else -toRatVec a) q → σ.sign a = s := by
    intro a ha s hpos
    have hqa := hq a ha
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, weightedDotQ_neg_left] at hpos
      cases hs : σ.sign a
      · rfl
      · rw [hs] at hqa; simp only [↓reduceIte] at hqa
        change 0 < weightedDotQ d (toRatVec a) q at hqa; linarith
    · simp only [↓reduceIte] at hpos
      cases hs : σ.sign a
      · rw [hs] at hqa; simp only [Bool.false_eq_true, ↓reduceIte] at hqa
        change weightedDotQ d (toRatVec a) q < 0 at hqa; linarith
      · rfl
  exact ⟨check a₁ ha₁ s₁ (hc _ (Finset.mem_insert_self _ _)),
    check a₂ ha₂ s₂ (hc _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

/-- Generic half-space constancy of top-degree wall-crossings across a wall `a₀` whose
lower-degree part vanishes on a half-space `{σ | σ.sign e_k = s}`. -/
private theorem halfspace_const_top_crossing {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (hL : 1 ≤ L) (k : I) (s : Bool)
    (P : (I → ℕ) → Prop) (hPadd : ∀ a b, P a → P b → P (a + b))
    (gShift : ScatteringGroup B₀ d (L + 1))
    (hIH : ∀ σ : Chamber (primVecs I L) d, σ.sign (Pi.single k 1) = s →
      truncHom B₀ d L gShift * (canonicalDiagram hB₀ hU L).eval σ ∈
        supportSubgroup hB₀ hU P (fun _ _ ha hb _ ↦ hPadd _ _ ha hb))
    {a₀ : I → ℕ} (ha₀ : a₀ ∈ primVecs I (L + 1)) (hne : a₀ ≠ Pi.single k 1)
    {n : I → ℕ} (hn_deg : expDeg n = L + 1) (hP_n : ¬ P n) {r : ℕ} (hn_eq : n = r • a₀)
    {σ₁ σ₂ τ₁ τ₂ : Chamber (primVecs I (L + 1)) d}
    (hσ : Adjacent (primVecs I (L + 1)) d a₀ σ₁ σ₂)
    (hτ : Adjacent (primVecs I (L + 1)) d a₀ τ₁ τ₂)
    (hsσ : σ₁.sign (Pi.single k 1) = s) (hsτ : τ₁.sign (Pi.single k 1) = s) :
    (logMap (((canonicalDiagram hB₀ hU (L + 1)).eval σ₁)⁻¹ *
      (canonicalDiagram hB₀ hU (L + 1)).eval σ₂)).coeff n =
    (logMap (((canonicalDiagram hB₀ hU (L + 1)).eval τ₁)⁻¹ *
      (canonicalDiagram hB₀ hU (L + 1)).eval τ₂)).coeff n := by
  set D := canonicalDiagram hB₀ hU (L + 1)
  set D₀ := canonicalDiagram hB₀ hU L
  set H₁ := supportSubgroup (L := L + 1) hB₀ hU P (fun _ _ ha hb _ ↦ hPadd _ _ ha hb)
  have hsub : primVecs I L ⊆ primVecs I (L + 1) := primVecs_mono (Nat.le_succ L)
  have hekL : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I (L + 1) := hsub hekL
  let E : Chamber (primVecs I (L + 1)) d → ScatteringGroup B₀ d (L + 1) :=
    fun σ ↦ gShift * D.eval σ
  let E₀ : Chamber (primVecs I (L + 1)) d → ScatteringGroup B₀ d L :=
    fun σ ↦ truncHom B₀ d L gShift * D₀.eval (restrictChamber hsub σ)
  have htrE : ∀ σ, truncHom B₀ d L (E σ) = E₀ σ := fun σ ↦ by
    simp only [E, E₀, D, D₀, map_mul, truncHom_canonicalDiagram]
  let φ : Chamber (primVecs I (L + 1)) d → (I → ℕ) → ℚ :=
    fun σ ↦ (logMap ((liftSection hB₀ hU (E₀ σ))⁻¹ * E σ)).coeff
  have hE_eq : ∀ σ, E σ = liftSection hB₀ hU (E₀ σ) * degElem hB₀ hU L (φ σ) := by
    intro σ
    have htr : truncHom B₀ d L ((liftSection hB₀ hU (E₀ σ))⁻¹ * E σ) = 1 := by
      rw [map_mul, map_inv, truncHom_liftSection, htrE, inv_mul_cancel]
    have hf := eq_degElem_of_truncHom_eq_one hB₀ hU htr
    rw [← hf]; group
  have hlift_H : ∀ σ, σ.sign (Pi.single k 1) = s → liftSection hB₀ hU (E₀ σ) ∈ H₁ := by
    intro σ hss m hne_m
    rw [logMap_liftSection, liftLie_coeff] at hne_m
    have hres : (restrictChamber hsub σ).sign (Pi.single k 1) = s := by
      rw [restrictChamber_sign hsub _ hekL]; exact hss
    exact hIH (restrictChamber hsub σ) hres m hne_m
  have hstep_eq : ∀ {x y : Chamber (primVecs I (L + 1)) d},
      x.sign (Pi.single k 1) = s → y.sign (Pi.single k 1) = s →
      (logMap ((D.eval x)⁻¹ * D.eval y)).coeff n = φ y n - φ x n := by
    intro x y hx hy
    have hmul : (D.eval x)⁻¹ * D.eval y = (E x)⁻¹ * E y := by simp only [E]; group
    rw [hmul, hE_eq x, hE_eq y]
    have hrearr : (liftSection hB₀ hU (E₀ x) * degElem hB₀ hU L (φ x))⁻¹ *
        (liftSection hB₀ hU (E₀ y) * degElem hB₀ hU L (φ y)) =
        ((liftSection hB₀ hU (E₀ x))⁻¹ * liftSection hB₀ hU (E₀ y)) *
          degElem hB₀ hU L (fun m ↦ φ y m - φ x m) := by
      have hc := degElem_mul_comm hB₀ hU (φ x) (liftSection hB₀ hU (E₀ y))
      have h1 : (degElem hB₀ hU L (φ x))⁻¹ * liftSection hB₀ hU (E₀ y) =
          liftSection hB₀ hU (E₀ y) * (degElem hB₀ hU L (φ x))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, mul_assoc, mul_inv_cancel, mul_one]
      have h2 : (degElem hB₀ hU L (φ x))⁻¹ * (liftSection hB₀ hU (E₀ x))⁻¹ =
          (liftSection hB₀ hU (E₀ x))⁻¹ * (degElem hB₀ hU L (φ x))⁻¹ := by
        rw [← degElem_neg]; exact degElem_mul_comm hB₀ hU (-φ x) _
      calc (liftSection hB₀ hU (E₀ x) * degElem hB₀ hU L (φ x))⁻¹ *
            (liftSection hB₀ hU (E₀ y) * degElem hB₀ hU L (φ y))
          = ((degElem hB₀ hU L (φ x))⁻¹ * (liftSection hB₀ hU (E₀ x))⁻¹) *
              liftSection hB₀ hU (E₀ y) * degElem hB₀ hU L (φ y) := by group
        _ = (liftSection hB₀ hU (E₀ x))⁻¹ * ((degElem hB₀ hU L (φ x))⁻¹ *
              liftSection hB₀ hU (E₀ y)) * degElem hB₀ hU L (φ y) := by rw [h2]; group
        _ = (liftSection hB₀ hU (E₀ x))⁻¹ * liftSection hB₀ hU (E₀ y) *
              ((degElem hB₀ hU L (φ x))⁻¹ * degElem hB₀ hU L (φ y)) := by rw [h1]; group
        _ = ((liftSection hB₀ hU (E₀ x))⁻¹ * liftSection hB₀ hU (E₀ y)) *
              degElem hB₀ hU L (fun m ↦ φ y m - φ x m) := by
              rw [← degElem_neg, ← degElem_add]; congr 2; ext m
              simp only [Pi.add_apply, Pi.neg_apply]; ring
    rw [hrearr, logMap_mul_degElem hB₀ hU, ScatteringLie.add_coeff, degLie_coeff]
    simp only [hn_deg, ↓reduceIte]
    have hH : (liftSection hB₀ hU (E₀ x))⁻¹ * liftSection hB₀ hU (E₀ y) ∈ H₁ :=
      H₁.mul_mem (H₁.inv_mem (hlift_H x hx)) (hlift_H y hy)
    have h0 : (logMap ((liftSection hB₀ hU (E₀ x))⁻¹ * liftSection hB₀ hU (E₀ y))).coeff n = 0 := by
      by_contra hnz
      exact hP_n (hH n hnz)
    rw [h0, zero_add]
  have hconst_quad : ∀ (sa : Bool) {x y : Chamber (primVecs I (L + 1)) d},
      x.sign (Pi.single k 1) = s → y.sign (Pi.single k 1) = s →
      x.sign a₀ = sa → y.sign a₀ = sa → φ x n = φ y n := by
    intro sa x y hxk hyk hxa hya
    obtain ⟨p, -, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
      (inCone_two_of_signs hek ha₀ s sa hxk hxa) (inCone_two_of_signs hek ha₀ s sa hyk hya)
    have hwalk : ∀ {v₁ v₂ : Chamber (primVecs I (L + 1)) d}
        (q : ChamberPath (primVecs I (L + 1)) d
          {if s then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1),
            if sa then toRatVec a₀ else -toRatVec a₀} v₁ v₂),
        φ v₁ n = φ v₂ n := by
      intro v₁ v₂ q
      induction q with
      | nil _ _ => rfl
      | cons h₁ hadj rest ih =>
        rename_i u₁ u₂ _ b
        have h1s := signs_of_inCone_two hek ha₀ s sa h₁
        have h2s := signs_of_inCone_two hek ha₀ s sa rest.start_inCone
        have hb_ne : b ≠ a₀ := by
          rintro rfl
          rcases hadj with h | h
          · rw [h.2.1] at h1s; rw [h.2.2.1] at h2s
            exact Bool.noConfusion (h1s.2.trans h2s.2.symm)
          · rw [h.2.2.1] at h1s; rw [h.2.1] at h2s
            exact Bool.noConfusion (h1s.2.trans h2s.2.symm)
        have hray : (D.eval u₁)⁻¹ * D.eval u₂ ∈ raySubgroup hB₀ hU b := D.wall_mem_symm hadj
        have hzero : (logMap ((D.eval u₁)⁻¹ * D.eval u₂)).coeff n = 0 := by
          by_contra hnz
          obtain ⟨r', hr'⟩ := hray n hnz
          have hr'1 : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 ↦
            hnz (by rw [hr', hr0, zero_smul]; exact (logMap _).coeff_zero)
          exact hb_ne (primVec_unique (primVecs_isPrimVec b (adjacentSymm_mem hadj))
            (primVecs_isPrimVec a₀ ha₀) hr'1 (hr'.symm.trans hn_eq)).1
        rw [hstep_eq h1s.1 h2s.1] at hzero
        have heq12 : φ u₁ n = φ u₂ n := by linarith
        exact heq12.trans ih
    exact hwalk p
  have hsσ₂ : σ₂.sign (Pi.single k 1) = s := by
    rw [← hσ.2.2.2 (Pi.single k 1) hek hne.symm]; exact hsσ
  have hsτ₂ : τ₂.sign (Pi.single k 1) = s := by
    rw [← hτ.2.2.2 (Pi.single k 1) hek hne.symm]; exact hsτ
  rw [hstep_eq hsσ hsσ₂, hstep_eq hsτ hsτ₂,
    hconst_quad true hsσ hsτ hσ.2.1 hτ.2.1,
    hconst_quad false hsσ₂ hsτ₂ hσ.2.2.1 hτ.2.2.1]

/-- Factor a `ChamberPath` product on a half-space into a bounded part `B` and a central
top-degree part `Z` whose `n`-coefficient tracks the unique occurrence of `a₀`. -/
private theorem path_factor_halfspace {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (P : (I → ℕ) → Prop) (hPadd : ∀ a b, P a → P b → P (a + b))
    (hPsmul : ∀ a r, 1 ≤ r → (P (r • a) ↔ P a))
    {C : Finset (I → ℚ)} {a₀ : I → ℕ} (ha₀ : a₀ ∈ primVecs I (L + 1)) (hPa₀ : ¬ P a₀)
    {n : I → ℕ} {r : ℕ} (hn_eq : n = r • a₀) (c : ℚ)
    (hc_const : ∀ x y : Chamber (primVecs I (L + 1)) d,
      InCone (primVecs I (L + 1)) d C x → InCone (primVecs I (L + 1)) d C y →
      Adjacent (primVecs I (L + 1)) d a₀ x y →
      (logMap (((canonicalDiagram hB₀ hU (L + 1)).eval x)⁻¹ *
        (canonicalDiagram hB₀ hU (L + 1)).eval y)).coeff n = c)
    (htr_kill : ∀ b ∈ primVecs I (L + 1), ¬ P b →
      ∀ x y : Chamber (primVecs I (L + 1)) d,
      InCone (primVecs I (L + 1)) d C x → InCone (primVecs I (L + 1)) d C y →
      AdjacentSymm (primVecs I (L + 1)) d b x y →
      truncHom B₀ d L (((canonicalDiagram hB₀ hU (L + 1)).eval x)⁻¹ *
        (canonicalDiagram hB₀ hU (L + 1)).eval y) = 1) :
    ∀ {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d}
      (p : ChamberPath (primVecs I (L + 1)) d C σ₁ σ₂),
      (pathWalls p).Nodup →
      ∃ (B Z : ScatteringGroup B₀ d (L + 1)),
        ((canonicalDiagram hB₀ hU (L + 1)).eval σ₁)⁻¹ *
          (canonicalDiagram hB₀ hU (L + 1)).eval σ₂ = B * Z ∧
        B ∈ supportSubgroup hB₀ hU P (fun _ _ ha hb _ ↦ hPadd _ _ ha hb) ∧
        truncHom B₀ d L Z = 1 ∧
        (a₀ ∉ pathWalls p → (logMap Z).coeff n = 0) ∧
        (a₀ ∈ pathWalls p → (logMap Z).coeff n = c ∨ (logMap Z).coeff n = -c) := by
  set D := canonicalDiagram hB₀ hU (L + 1)
  set H := supportSubgroup hB₀ hU P (fun _ _ ha hb _ ↦ hPadd _ _ ha hb)
  intro σ₁ σ₂ p
  induction p with
  | nil σ _ =>
    intro _
    exact ⟨1, 1, by simp, H.one_mem, map_one _, fun _ ↦ by simp [logMap_one hB₀ hU],
      fun h ↦ absurd h List.not_mem_nil⟩
  | cons h₁ hadj rest ih =>
    rename_i x y z b
    intro hnd
    rw [pathWalls_cons, List.nodup_cons] at hnd
    obtain ⟨B', Z', hprod', hB', htrZ', hnot', hmem'⟩ := ih hnd.2
    set u := (D.eval x)⁻¹ * D.eval y
    have hstep_mul : (D.eval x)⁻¹ * D.eval z = u * (B' * Z') := by
      rw [← hprod']; simp only [u]; group
    have hu_ray : u ∈ raySubgroup hB₀ hU b := D.wall_mem_symm hadj
    by_cases hPb : P b
    · have huH : u ∈ H := by
        intro m hne
        obtain ⟨r', rfl⟩ := hu_ray m hne
        have hr' : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 ↦
          hne (by rw [hr0, zero_smul]; exact (logMap u).coeff_zero)
        exact (hPsmul b r' hr').mpr hPb
      have hba₀ : b ≠ a₀ := fun heq ↦ hPa₀ (heq ▸ hPb)
      refine ⟨u * B', Z', by rw [hstep_mul, ← mul_assoc], H.mul_mem huH hB', htrZ', ?_, ?_⟩
      · intro hna
        exact hnot' fun hm ↦ hna (List.mem_cons_of_mem b hm)
      · intro ha_in
        rcases List.mem_cons.mp ha_in with rfl | hm
        · exact absurd rfl hba₀
        · exact hmem' hm
    · have htru : truncHom B₀ d L u = 1 :=
        htr_kill b (adjacentSymm_mem hadj) hPb x y h₁ rest.start_inCone hadj
      set fu := (logMap u).coeff
      have hfu := eq_degElem_of_truncHom_eq_one hB₀ hU htru
      have hcomm : u * B' = B' * u := by rw [hfu]; exact degElem_mul_comm hB₀ hU fu B'
      have hZ_log : (logMap (u * Z')).coeff n = (logMap u).coeff n + (logMap Z').coeff n := by
        rw [hfu, logMap_degElem_mul hB₀ hU, ScatteringLie.add_coeff, logMap_degElem]
      refine ⟨B', u * Z', by rw [hstep_mul, ← mul_assoc, hcomm, mul_assoc], hB',
        by rw [map_mul, htru, htrZ', one_mul], ?_, ?_⟩
      · intro hna
        have hba₀ : b ≠ a₀ := fun heq ↦ hna (heq ▸ List.mem_cons_self ..)
        have hna' : a₀ ∉ pathWalls rest := fun hm ↦ hna (List.mem_cons_of_mem b hm)
        have hu0 : (logMap u).coeff n = 0 := by
          by_contra hnz
          obtain ⟨r', hr'⟩ := hu_ray n hnz
          have hr'1 : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 ↦
            hnz (by rw [hr', hr0, zero_smul]; exact (logMap u).coeff_zero)
          exact hba₀ (primVec_unique (primVecs_isPrimVec b (adjacentSymm_mem hadj))
            (primVecs_isPrimVec a₀ ha₀) hr'1 (hr'.symm.trans hn_eq)).1
        rw [hZ_log, hu0, hnot' hna', zero_add]
      · intro ha_in
        rcases List.mem_cons.mp ha_in with rfl | hm
        · have hz0 := hnot' hnd.1
          rw [hZ_log, hz0, add_zero]
          rcases hadj with h | h
          · exact Or.inl (hc_const x y h₁ rest.start_inCone h)
          · have hinv : u = ((D.eval y)⁻¹ * D.eval x)⁻¹ := by simp [u]
            rw [hinv, logMap_inv hB₀ hU, ScatteringLie.neg_coeff,
              hc_const y x rest.start_inCone h₁ h]
            exact Or.inr rfl
        · have hba₀ : b ≠ a₀ := fun heq ↦ hnd.1 (heq ▸ hm)
          have hu0 : (logMap u).coeff n = 0 := by
            by_contra hnz
            obtain ⟨r', hr'⟩ := hu_ray n hnz
            have hr'1 : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 ↦
              hnz (by rw [hr', hr0, zero_smul]; exact (logMap u).coeff_zero)
            exact hba₀ (primVec_unique (primVecs_isPrimVec b (adjacentSymm_mem hadj))
              (primVecs_isPrimVec a₀ ha₀) hr'1 (hr'.symm.trans hn_eq)).1
          rw [hZ_log, hu0, zero_add]
          exact hmem' hm

/-! ### 3. The Bounded-`n_k` Theorem -/

/-- Joint bounded-`n_k` invariant on `H_{e_k}^+` and `H_{e_k}^-`, proved by induction on `L ≥ 1`. -/
theorem canonicalDiagram_bounded_pair {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) :
    ∀ (L : ℕ), 1 ≤ L →
      (∀ σ : Chamber (primVecs I L) d, σ.sign (Pi.single k 1) = true →
        (canonicalDiagram hB₀ hU L).eval σ ∈ boundedPosSubgroup hB₀ hU k) ∧
      (∀ σ : Chamber (primVecs I L) d, σ.sign (Pi.single k 1) = false →
        (initWallElem hB₀ hU L k)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ ∈
          boundedNegSubgroup hB₀ hU k) := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro _
    by_cases hL0 : L = 0
    · -- Base case `L + 1 = 1`: every primitive wall of degree `≤ 1` is a coordinate vector `e_j`
      subst hL0
      set D := canonicalDiagram hB₀ hU 1
      have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I 1 := single_mem_primVecs le_rfl k
      have hwall_single : ∀ a ∈ primVecs I 1, ∃ j : I, a = Pi.single j 1 := by
        intro a ha
        obtain ⟨hdeg, hne0, _⟩ := mem_primVecs.mp ha
        have hex : ∃ j : I, a j ≠ 0 := by
          by_contra h; push Not at h; exact hne0 (funext h)
        obtain ⟨j, hj⟩ := hex
        have hle : a j ≤ expDeg a :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have haj1 : a j = 1 := by omega
        have hrest : ∀ i, i ≠ j → a i = 0 := by
          intro i hij
          have hpair : a i + a j ≤ expDeg a := by
            rw [expDeg_def]
            have hsub : ({i, j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := a) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair hij] at hsum
          omega
        exact ⟨j, funext fun i ↦ by
          by_cases hi : i = j
          · subst hi; simp [haj1]
          · simp [hi, hrest i hi]⟩
      have hpos_part : ∀ σ : Chamber (primVecs I 1) d, σ.sign (Pi.single k 1) = true →
          D.eval σ ∈ boundedPosSubgroup hB₀ hU k := by
        intro σ hσ
        set σ₀ := posChamber (primVecs I 1) d hB₀.pos primVecs_ne_zero
        have hσ₀ : σ₀.sign (Pi.single k 1) = true :=
          posChamber_sign hB₀.pos primVecs_ne_zero hek
        obtain ⟨p, -, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
          (inCone_single_of_sign hek true hσ₀) (inCone_single_of_sign hek true hσ)
        have hmul : D.eval σ = D.eval σ₀ * ((D.eval σ₀)⁻¹ * D.eval σ) := by group
        rw [hmul, ← pathProd_telescoping D.eval p, D.eval_pos, one_mul]
        have hwalk : ∀ {x y : Chamber (primVecs I 1) d}
            (q : ChamberPath (primVecs I 1) d
              {if true then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1)} x y),
            pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) q ∈ boundedPosSubgroup hB₀ hU k := by
          intro x y q
          induction q with
          | nil _ _ => exact (boundedPosSubgroup hB₀ hU k).one_mem
          | cons h₁ hadj rest ihp =>
            rename_i u v _ a
            simp only [pathProd_cons]
            have hane : a ≠ Pi.single k 1 := by
              rintro rfl
              have hs1 := sign_single_of_inCone hek true h₁
              have hs2 := sign_single_of_inCone hek true rest.start_inCone
              rcases hadj with h | h
              · rw [h.2.1] at hs1; rw [h.2.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
              · rw [h.2.2.1] at hs1; rw [h.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
            obtain ⟨j, rfl⟩ := hwall_single a (adjacentSymm_mem hadj)
            have hjk : j ≠ k := fun h ↦ hane (h ▸ rfl)
            exact (boundedPosSubgroup hB₀ hU k).mul_mem
              (raySubgroup_le_boundedPosSubgroup hB₀ hU k (single_boundedPosPred_of_ne B₀ hjk)
                (D.wall_mem_symm hadj))
              ihp
        exact hwalk p
      have hneg_part : ∀ σ : Chamber (primVecs I 1) d, σ.sign (Pi.single k 1) = false →
          (initWallElem hB₀ hU 1 k)⁻¹ * D.eval σ ∈ boundedNegSubgroup hB₀ hU k := by
        intro σ hσ
        obtain ⟨σk, hadjk⟩ := exists_adjacent_posChamber_single hB₀.pos le_rfl k
        have hσk_val : D.eval σk = initWallElem hB₀ hU 1 k := by
          have h := diagram_initWall_eq D le_rfl k hadjk
          rwa [D.eval_pos, inv_one, one_mul] at h
        obtain ⟨p, -, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
          (inCone_single_of_sign hek false hadjk.2.2.1) (inCone_single_of_sign hek false hσ)
        have hmul : (initWallElem hB₀ hU 1 k)⁻¹ * D.eval σ = (D.eval σk)⁻¹ * D.eval σ := by
          rw [hσk_val]
        rw [hmul, ← pathProd_telescoping D.eval p]
        have hwalk : ∀ {x y : Chamber (primVecs I 1) d}
            (q : ChamberPath (primVecs I 1) d
              {if false then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1)} x y),
            pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) q ∈ boundedNegSubgroup hB₀ hU k := by
          intro x y q
          induction q with
          | nil _ _ => exact (boundedNegSubgroup hB₀ hU k).one_mem
          | cons h₁ hadj rest ihp =>
            rename_i u v _ a
            simp only [pathProd_cons]
            have hane : a ≠ Pi.single k 1 := by
              rintro rfl
              have hs1 := sign_single_of_inCone hek false h₁
              have hs2 := sign_single_of_inCone hek false rest.start_inCone
              rcases hadj with h | h
              · rw [h.2.1] at hs1; rw [h.2.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
              · rw [h.2.2.1] at hs1; rw [h.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
            obtain ⟨j, rfl⟩ := hwall_single a (adjacentSymm_mem hadj)
            have hjk : j ≠ k := fun h ↦ hane (h ▸ rfl)
            exact (boundedNegSubgroup hB₀ hU k).mul_mem
              (raySubgroup_le_boundedNegSubgroup hB₀ hU k (single_boundedNegPred_of_ne B₀ hjk)
                (D.wall_mem_symm hadj))
              ihp
        exact hwalk p
      exact ⟨hpos_part, hneg_part⟩
    · -- Inductive step `L → L + 1` with `1 ≤ L`
      have hL : 1 ≤ L := Nat.pos_of_ne_zero hL0
      obtain ⟨ihPos, ihNeg⟩ := ih hL
      set D := canonicalDiagram hB₀ hU (L + 1)
      set D₀ := canonicalDiagram hB₀ hU L
      have hsub : primVecs I L ⊆ primVecs I (L + 1) := primVecs_mono (Nat.le_succ L)
      have hekL : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
      have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I (L + 1) := hsub hekL
      -- Truncation kills crossing across any unbounded wall in its half-space
      have htr_pos : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
          ¬ boundedPosPred B₀ k a → AdjacentSymm (primVecs I (L + 1)) d a σ₁ σ₂ →
          σ₁.sign (Pi.single k 1) = true → σ₂.sign (Pi.single k 1) = true →
          truncHom B₀ d L ((D.eval σ₁)⁻¹ * D.eval σ₂) = 1 := by
        intro a σ₁ σ₂ hnb hadj h1 h2
        have htr_ray := truncHom_mem_raySubgroup hB₀ hU (D.wall_mem_symm hadj)
        have htr_b : truncHom B₀ d L ((D.eval σ₁)⁻¹ * D.eval σ₂) ∈ boundedPosSubgroup hB₀ hU k := by
          rw [map_mul, map_inv, truncHom_canonicalDiagram, truncHom_canonicalDiagram]
          have h1' : (restrictChamber hsub σ₁).sign (Pi.single k 1) = true := by
            rw [restrictChamber_sign hsub _ hekL]; exact h1
          have h2' : (restrictChamber hsub σ₂).sign (Pi.single k 1) = true := by
            rw [restrictChamber_sign hsub _ hekL]; exact h2
          exact (boundedPosSubgroup hB₀ hU k).mul_mem
            ((boundedPosSubgroup hB₀ hU k).inv_mem (ihPos _ h1')) (ihPos _ h2')
        exact eq_one_of_mem_ray_and_boundedPos hB₀ hU k hnb htr_ray htr_b
      have htr_neg : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
          ¬ boundedNegPred B₀ k a → AdjacentSymm (primVecs I (L + 1)) d a σ₁ σ₂ →
          σ₁.sign (Pi.single k 1) = false → σ₂.sign (Pi.single k 1) = false →
          truncHom B₀ d L ((D.eval σ₁)⁻¹ * D.eval σ₂) = 1 := by
        intro a σ₁ σ₂ hnb hadj h1 h2
        have htr_ray := truncHom_mem_raySubgroup hB₀ hU (D.wall_mem_symm hadj)
        have htr_b : truncHom B₀ d L ((D.eval σ₁)⁻¹ * D.eval σ₂) ∈ boundedNegSubgroup hB₀ hU k := by
          rw [map_mul, map_inv, truncHom_canonicalDiagram, truncHom_canonicalDiagram]
          have hrew : (D₀.eval (restrictChamber hsub σ₁))⁻¹ * D₀.eval (restrictChamber hsub σ₂) =
              ((initWallElem hB₀ hU L k)⁻¹ * D₀.eval (restrictChamber hsub σ₁))⁻¹ *
                ((initWallElem hB₀ hU L k)⁻¹ * D₀.eval (restrictChamber hsub σ₂)) := by group
          rw [hrew]
          have h1' : (restrictChamber hsub σ₁).sign (Pi.single k 1) = false := by
            rw [restrictChamber_sign hsub _ hekL]; exact h1
          have h2' : (restrictChamber hsub σ₂).sign (Pi.single k 1) = false := by
            rw [restrictChamber_sign hsub _ hekL]; exact h2
          exact (boundedNegSubgroup hB₀ hU k).mul_mem
            ((boundedNegSubgroup hB₀ hU k).inv_mem (ihNeg _ h1')) (ihNeg _ h2')
        exact eq_one_of_mem_ray_and_boundedNeg hB₀ hU k hnb htr_ray htr_b
      have hIH_pos' : ∀ σ : Chamber (primVecs I L) d, σ.sign (Pi.single k 1) = true →
          truncHom B₀ d L (1 : ScatteringGroup B₀ d (L + 1)) * D₀.eval σ ∈
            boundedPosSubgroup hB₀ hU k := fun σ hσ ↦ by
        rw [map_one, one_mul]; exact ihPos σ hσ
      have hIH_neg' : ∀ σ : Chamber (primVecs I L) d, σ.sign (Pi.single k 1) = false →
          truncHom B₀ d L (initWallElem hB₀ hU (L + 1) k)⁻¹ * D₀.eval σ ∈
            boundedNegSubgroup hB₀ hU k := fun σ hσ ↦ by
        rw [map_inv, truncHom_initWallElem]; exact ihNeg σ hσ
      -- Claim 1a: `¬ boundedPosPred` with `0 ≤ -p*(a₀)_k` vanishes on `H_{e_k}^+`
      have hclaim1a : ∀ {a₀ : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
          a₀ ≠ Pi.single k 1 → ¬ boundedPosPred B₀ k a₀ → 0 ≤ -pStar B₀ (toIntVec a₀) k →
          Adjacent (primVecs I (L + 1)) d a₀ σ₁ σ₂ → σ₁.sign (Pi.single k 1) = true →
          (D.eval σ₁)⁻¹ * D.eval σ₂ = 1 := by
        intro a₀ σ₁ σ₂ hne hnb hp hadj hs₁
        have hs₂ : σ₂.sign (Pi.single k 1) = true := by
          rw [← hadj.2.2.2 (Pi.single k 1) hek hne.symm]; exact hs₁
        have htr := htr_pos hnb (Or.inl hadj) hs₁ hs₂
        refine eq_one_of_truncHom_eq_one_of_deg_zero hB₀ hU htr fun n hn_deg ↦ ?_
        by_contra hnz
        obtain ⟨r, hr_eq⟩ := D.wall_mem hadj n hnz
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
          hnz (by rw [hr_eq, hr0, zero_smul]; exact (logMap _).coeff_zero)
        have hnb_n : ¬ boundedPosPred B₀ k n := by
          rw [hr_eq, boundedPosPred_smul_iff hr1]; exact hnb
        obtain ⟨τ₁, τ₂, hnn, hτs⟩ : ∃ τ₁ τ₂,
            NearNeg (primVecs I (L + 1)) d B₀ a₀ τ₁ τ₂ ∧ τ₁.sign (Pi.single k 1) = true := by
          rcases eq_or_lt_of_le hp with hp0 | hppos
          · have hpz : pStar B₀ (toIntVec a₀) k = 0 := by linarith
            exact exists_nearNeg_with_ek_sign hB₀ primVecs_isPrimVec hadj.1 k hek hne hpz true
          · obtain ⟨τ₁, τ₂, hnn⟩ := exists_nearNeg hB₀ primVecs_isPrimVec hadj.1
            have hdot : 0 < dotQ d (Pi.single k 1) (-pStarQ B₀ (toRatVec a₀)) := by
              rw [dotQ_single_neg_pStarQ]
              exact mul_pos (Int.cast_pos.mpr (hB₀.pos k)) (Int.cast_pos.mpr hppos)
            refine ⟨τ₁, τ₂, hnn, ?_⟩
            rw [hnn.2 (Pi.single k 1) hek hdot.ne']; simp [hdot]
        have hconst := halfspace_const_top_crossing hL k true (boundedPosPred B₀ k)
          (fun _ _ ha hb ↦ boundedPosPred_add ha hb) 1 hIH_pos' hadj.1 hne hn_deg hnb_n hr_eq
          hadj hnn.1 hs₁ hτs
        rw [D.incoming_other (not_single_of_not_boundedPos hne hnb) hnn, logMap_one hB₀ hU,
          ScatteringLie.zero_coeff] at hconst
        exact hnz hconst
      -- Claim 2a: `¬ boundedNegPred` with `-p*(a₀)_k ≤ 0` vanishes on `H_{e_k}^-`
      have hclaim2a : ∀ {a₀ : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
          a₀ ≠ Pi.single k 1 → ¬ boundedNegPred B₀ k a₀ → -pStar B₀ (toIntVec a₀) k ≤ 0 →
          Adjacent (primVecs I (L + 1)) d a₀ σ₁ σ₂ → σ₁.sign (Pi.single k 1) = false →
          (D.eval σ₁)⁻¹ * D.eval σ₂ = 1 := by
        intro a₀ σ₁ σ₂ hne hnb hp hadj hs₁
        have hs₂ : σ₂.sign (Pi.single k 1) = false := by
          rw [← hadj.2.2.2 (Pi.single k 1) hek hne.symm]; exact hs₁
        have htr := htr_neg hnb (Or.inl hadj) hs₁ hs₂
        refine eq_one_of_truncHom_eq_one_of_deg_zero hB₀ hU htr fun n hn_deg ↦ ?_
        by_contra hnz
        obtain ⟨r, hr_eq⟩ := D.wall_mem hadj n hnz
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
          hnz (by rw [hr_eq, hr0, zero_smul]; exact (logMap _).coeff_zero)
        have hnb_n : ¬ boundedNegPred B₀ k n := by
          rw [hr_eq, boundedNegPred_smul_iff hr1]; exact hnb
        obtain ⟨τ₁, τ₂, hnn, hτs⟩ : ∃ τ₁ τ₂,
            NearNeg (primVecs I (L + 1)) d B₀ a₀ τ₁ τ₂ ∧ τ₁.sign (Pi.single k 1) = false := by
          rcases eq_or_lt_of_le hp with hp0 | hpneg
          · have hpz : pStar B₀ (toIntVec a₀) k = 0 := by linarith
            exact exists_nearNeg_with_ek_sign hB₀ primVecs_isPrimVec hadj.1 k hek hne hpz false
          · obtain ⟨τ₁, τ₂, hnn⟩ := exists_nearNeg hB₀ primVecs_isPrimVec hadj.1
            have hdot : dotQ d (Pi.single k 1) (-pStarQ B₀ (toRatVec a₀)) < 0 := by
              rw [dotQ_single_neg_pStarQ]
              exact mul_neg_of_pos_of_neg (Int.cast_pos.mpr (hB₀.pos k))
                (Int.cast_lt_zero.mpr hpneg)
            refine ⟨τ₁, τ₂, hnn, ?_⟩
            rw [hnn.2 (Pi.single k 1) hek hdot.ne]; simp [not_lt.mpr hdot.le]
        have hconst := halfspace_const_top_crossing hL k false (boundedNegPred B₀ k)
          (fun _ _ ha hb ↦ boundedNegPred_add ha hb) (initWallElem hB₀ hU (L + 1) k)⁻¹ hIH_neg'
          hadj.1 hne hn_deg hnb_n hr_eq hadj hnn.1 hs₁ hτs
        rw [D.incoming_other (not_single_of_not_boundedNeg hne hnb) hnn, logMap_one hB₀ hU,
          ScatteringLie.zero_coeff] at hconst
        exact hnz hconst
      -- Claim 1b: `¬ boundedPosPred` with `-p*(a₀)_k < 0` vanishes on `H_{e_k}^+`
      have hclaim1b : ∀ {a₀ : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
          a₀ ≠ Pi.single k 1 → ¬ boundedPosPred B₀ k a₀ → -pStar B₀ (toIntVec a₀) k < 0 →
          Adjacent (primVecs I (L + 1)) d a₀ σ₁ σ₂ → σ₁.sign (Pi.single k 1) = true →
          (D.eval σ₁)⁻¹ * D.eval σ₂ = 1 := by
        intro a₀ σ₁ σ₂ hne hnb hp hadj hs₁
        have hs₂ : σ₂.sign (Pi.single k 1) = true := by
          rw [← hadj.2.2.2 (Pi.single k 1) hek hne.symm]; exact hs₁
        have htr := htr_pos hnb (Or.inl hadj) hs₁ hs₂
        refine eq_one_of_truncHom_eq_one_of_deg_zero hB₀ hU htr fun n hn_deg ↦ ?_
        by_contra hnz
        obtain ⟨r, hr_eq⟩ := D.wall_mem hadj n hnz
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
          hnz (by rw [hr_eq, hr0, zero_smul]; exact (logMap _).coeff_zero)
        have hnb_n : ¬ boundedPosPred B₀ k n := by
          rw [hr_eq, boundedPosPred_smul_iff hr1]; exact hnb
        obtain ⟨τ₁, τ₂, τ₃, τ₄, pPos, pNeg, h14, h23, hndPos, _, haPos, _, hPosProp, hNegProp⟩ :=
          exists_codim2_square hB₀.pos primVecs_isPrimVec k hek hadj.1 hne
        -- Every wall on `pNeg` has `p*(b)_k > 0`; non-bounded ones vanish by Claim 2a
        let Sneg : Subgroup (ScatteringGroup B₀ d (L + 1)) :=
          supportSubgroup hB₀ hU
            (fun m ↦ boundedNegPred B₀ k m ∧ 0 ≤ pStar B₀ (toIntVec m) k)
            (fun a b ha hb _ ↦ ⟨boundedNegPred_add ha.1 hb.1, by
              have hadd : toIntVec (a + b) = toIntVec a + toIntVec b := by
                ext i; simp [toIntVec_apply]
              rw [hadd, pStar_add, Pi.add_apply]; linarith [ha.2, hb.2]⟩)
        have hpNeg_mem : (D.eval τ₄)⁻¹ * D.eval τ₃ ∈ Sneg := by
          rw [← pathProd_telescoping D.eval pNeg]
          have hwalk : ∀ {x y : Chamber (primVecs I (L + 1)) d}
              (p : ChamberPath (primVecs I (L + 1)) d {-toRatVec (Pi.single k 1)} x y),
              (∀ b ∈ pathWalls p, b ≠ Pi.single k 1 ∧
                ∃ α : ℚ, 0 < α ∧ ∀ j ≠ k, (b j : ℚ) = α * (a₀ j : ℚ)) →
              pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) p ∈ Sneg := by
            intro x y p
            induction p with
            | nil _ _ => intro _; exact Sneg.one_mem
            | cons h₁ hadj' rest ihp =>
              rename_i u₁ u₂ _ b
              intro hprop
              simp only [pathProd_cons]
              obtain ⟨hbne, α, hα, hcoord⟩ := hprop b (List.mem_cons_self ..)
              have hpb_pos : 0 < pStar B₀ (toIntVec b) k := by
                have hq : (pStar B₀ (toIntVec b) k : ℚ) = α * (pStar B₀ (toIntVec a₀) k : ℚ) := by
                  simp only [pStar_apply, toIntVec_apply, Int.cast_neg, Int.cast_sum, Int.cast_mul,
                    Int.cast_natCast, mul_neg, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hjk : j = k
                  · subst hjk; simp [hB₀.apply_self j]
                  · rw [hcoord j hjk]; ring
                have hposq : (0 : ℚ) < (pStar B₀ (toIntVec b) k : ℚ) := by
                  rw [hq]
                  exact mul_pos hα (Int.cast_pos.mpr (by linarith))
                exact_mod_cast hposq
              have hstep : (D.eval u₁)⁻¹ * D.eval u₂ ∈ Sneg := by
                by_cases hbb : boundedNegPred B₀ k b
                · have hray := D.wall_mem_symm hadj'
                  intro m hne_m
                  obtain ⟨r', rfl⟩ := hray m hne_m
                  have hr' : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 ↦
                    hne_m (by rw [hr0, zero_smul]; exact (logMap _).coeff_zero)
                  refine ⟨(boundedNegPred_smul_iff hr').mpr hbb, ?_⟩
                  have hv : toIntVec (r' • b) = (r' : ℤ) • toIntVec b := by
                    ext i; simp [toIntVec_apply]
                  rw [hv, pStar_smul, Pi.smul_apply, smul_eq_mul]
                  exact mul_nonneg (Int.natCast_nonneg r') hpb_pos.le
                · have hu1s := sign_single_of_inCone hek false h₁
                  have hu2s := sign_single_of_inCone hek false rest.start_inCone
                  have heq1 : (D.eval u₁)⁻¹ * D.eval u₂ = 1 := by
                    rcases hadj' with h | h
                    · exact hclaim2a hbne hbb (by linarith) h hu1s
                    · have h1 := hclaim2a hbne hbb (by linarith) h hu2s
                      calc (D.eval u₁)⁻¹ * D.eval u₂ = ((D.eval u₂)⁻¹ * D.eval u₁)⁻¹ := by group
                        _ = 1⁻¹ := by rw [h1]
                        _ = 1 := inv_one
                  rw [heq1]; exact Sneg.one_mem
              exact Sneg.mul_mem hstep (ihp fun c hc ↦ hprop c (List.mem_cons_of_mem b hc))
          exact hwalk pNeg hNegProp
        -- Conjugate across `e_k^⊥`: `P_+ = g_k * P_- * g_k⁻¹ ∈ boundedPosSubgroup`
        have hconj : (D.eval τ₁)⁻¹ * D.eval τ₂ =
            initWallElem hB₀ hU (L + 1) k * ((D.eval τ₄)⁻¹ * D.eval τ₃) *
              (initWallElem hB₀ hU (L + 1) k)⁻¹ := by
          have h4 := diagram_initWall_eq D (by omega) k h14
          have h3 := diagram_initWall_eq D (by omega) k h23
          have hd4 : D.eval τ₄ = D.eval τ₁ * initWallElem hB₀ hU (L + 1) k := by
            rw [← h4]; group
          have hd3 : D.eval τ₃ = D.eval τ₂ * initWallElem hB₀ hU (L + 1) k := by
            rw [← h3]; group
          rw [hd4, hd3]; group
        have hpPos_mem : (D.eval τ₁)⁻¹ * D.eval τ₂ ∈ boundedPosSubgroup hB₀ hU k := by
          rw [hconj]
          exact conj_initWallElem_mem_boundedPos hB₀ hU k hpNeg_mem
        -- Factor `P_+ = B * Z` along `pPos` to extract the top-degree `a₀`-crossing
        set c := (logMap ((D.eval σ₁)⁻¹ * D.eval σ₂)).coeff n
        obtain ⟨B, Z, hBZ, hB, _, _, hZ_mem⟩ := path_factor_halfspace (boundedPosPred B₀ k)
          (fun _ _ ha hb ↦ boundedPosPred_add ha hb) (fun _ _ h ↦ boundedPosPred_smul_iff h)
          hadj.1 hnb hr_eq c
          (fun x y hx hy hxy ↦
            halfspace_const_top_crossing hL k true (boundedPosPred B₀ k)
              (fun _ _ ha hb ↦ boundedPosPred_add ha hb) 1 hIH_pos' hadj.1 hne hn_deg hnb_n
              hr_eq hxy hadj (sign_single_of_inCone hek true hx) hs₁)
          (fun b _ hnb_b x y hx hy hxy ↦
            htr_pos hnb_b hxy (sign_single_of_inCone hek true hx)
              (sign_single_of_inCone hek true hy))
          pPos hndPos
        have hZ_in : Z ∈ boundedPosSubgroup hB₀ hU k := by
          have heq : Z = B⁻¹ * ((D.eval τ₁)⁻¹ * D.eval τ₂) := by rw [hBZ]; group
          rw [heq]
          exact (boundedPosSubgroup hB₀ hU k).mul_mem
            ((boundedPosSubgroup hB₀ hU k).inv_mem hB) hpPos_mem
        have hZ0 : (logMap Z).coeff n = 0 := by
          by_contra hne_z; exact hnb_n (hZ_in n hne_z)
        rcases hZ_mem haPos with hc0 | hc0
        · exact hnz (hc0.symm.trans hZ0)
        · exact hnz (by linarith)
      -- Claim 2b: `¬ boundedNegPred` with `0 < -p*(a₀)_k` vanishes on `H_{e_k}^-`
      have hclaim2b : ∀ {a₀ : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
          a₀ ≠ Pi.single k 1 → ¬ boundedNegPred B₀ k a₀ → 0 < -pStar B₀ (toIntVec a₀) k →
          Adjacent (primVecs I (L + 1)) d a₀ σ₁ σ₂ → σ₁.sign (Pi.single k 1) = false →
          (D.eval σ₁)⁻¹ * D.eval σ₂ = 1 := by
        intro a₀ σ₁ σ₂ hne hnb hp hadj hs₁
        have hs₂ : σ₂.sign (Pi.single k 1) = false := by
          rw [← hadj.2.2.2 (Pi.single k 1) hek hne.symm]; exact hs₁
        have htr := htr_neg hnb (Or.inl hadj) hs₁ hs₂
        refine eq_one_of_truncHom_eq_one_of_deg_zero hB₀ hU htr fun n hn_deg ↦ ?_
        by_contra hnz
        obtain ⟨r, hr_eq⟩ := D.wall_mem hadj n hnz
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦
          hnz (by rw [hr_eq, hr0, zero_smul]; exact (logMap _).coeff_zero)
        have hnb_n : ¬ boundedNegPred B₀ k n := by
          rw [hr_eq, boundedNegPred_smul_iff hr1]; exact hnb
        obtain ⟨τ₁, τ₂, τ₃, τ₄, pPos, pNeg, h14, h23, _, hndNeg, _, haNeg, hPosProp, _⟩ :=
          exists_codim2_square hB₀.pos primVecs_isPrimVec k hek hadj.1 hne
        -- Every wall on `pPos` has `-p*(b)_k > 0`; non-bounded ones vanish by Claim 1a
        let Spos : Subgroup (ScatteringGroup B₀ d (L + 1)) :=
          supportSubgroup hB₀ hU
            (fun m ↦ boundedPosPred B₀ k m ∧ 0 ≤ -pStar B₀ (toIntVec m) k)
            (fun a b ha hb _ ↦ ⟨boundedPosPred_add ha.1 hb.1, by
              have hadd : toIntVec (a + b) = toIntVec a + toIntVec b := by
                ext i; simp [toIntVec_apply]
              rw [hadd, pStar_add, Pi.add_apply]; linarith [ha.2, hb.2]⟩)
        have hpPos_mem : (D.eval τ₁)⁻¹ * D.eval τ₂ ∈ Spos := by
          rw [← pathProd_telescoping D.eval pPos]
          have hwalk : ∀ {x y : Chamber (primVecs I (L + 1)) d}
              (p : ChamberPath (primVecs I (L + 1)) d {toRatVec (Pi.single k 1)} x y),
              (∀ b ∈ pathWalls p, b ≠ Pi.single k 1 ∧
                ∃ α : ℚ, 0 < α ∧ ∀ j ≠ k, (b j : ℚ) = α * (a₀ j : ℚ)) →
              pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) p ∈ Spos := by
            intro x y p
            induction p with
            | nil _ _ => intro _; exact Spos.one_mem
            | cons h₁ hadj' rest ihp =>
              rename_i u₁ u₂ _ b
              intro hprop
              simp only [pathProd_cons]
              obtain ⟨hbne, α, hα, hcoord⟩ := hprop b (List.mem_cons_self ..)
              have hpb_pos : 0 < -pStar B₀ (toIntVec b) k := by
                have hq : ((-pStar B₀ (toIntVec b) k : ℤ) : ℚ) =
                    α * ((-pStar B₀ (toIntVec a₀) k : ℤ) : ℚ) := by
                  simp only [pStar_apply, neg_neg, toIntVec_apply, Int.cast_sum, Int.cast_mul,
                    Int.cast_natCast, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hjk : j = k
                  · subst hjk; simp [hB₀.apply_self j]
                  · rw [hcoord j hjk]; ring
                have hposq : (0 : ℚ) < ((-pStar B₀ (toIntVec b) k : ℤ) : ℚ) := by
                  rw [hq]; exact mul_pos hα (Int.cast_pos.mpr hp)
                exact_mod_cast hposq
              have hstep : (D.eval u₁)⁻¹ * D.eval u₂ ∈ Spos := by
                by_cases hbb : boundedPosPred B₀ k b
                · have hray := D.wall_mem_symm hadj'
                  intro m hne_m
                  obtain ⟨r', rfl⟩ := hray m hne_m
                  have hr' : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 ↦
                    hne_m (by rw [hr0, zero_smul]; exact (logMap _).coeff_zero)
                  refine ⟨(boundedPosPred_smul_iff hr').mpr hbb, ?_⟩
                  have hv : toIntVec (r' • b) = (r' : ℤ) • toIntVec b := by
                    ext i; simp [toIntVec_apply]
                  rw [hv, pStar_smul, Pi.smul_apply, smul_eq_mul, ← mul_neg]
                  exact mul_nonneg (Int.natCast_nonneg r') hpb_pos.le
                · have hu1s := sign_single_of_inCone hek true h₁
                  have hu2s := sign_single_of_inCone hek true rest.start_inCone
                  have heq1 : (D.eval u₁)⁻¹ * D.eval u₂ = 1 := by
                    rcases hadj' with h | h
                    · exact hclaim1a hbne hbb hpb_pos.le h hu1s
                    · have h1 := hclaim1a hbne hbb hpb_pos.le h hu2s
                      calc (D.eval u₁)⁻¹ * D.eval u₂ = ((D.eval u₂)⁻¹ * D.eval u₁)⁻¹ := by group
                        _ = 1⁻¹ := by rw [h1]
                        _ = 1 := inv_one
                  rw [heq1]; exact Spos.one_mem
              exact Spos.mul_mem hstep (ihp fun c hc ↦ hprop c (List.mem_cons_of_mem b hc))
          exact hwalk pPos hPosProp
        -- Conjugate across `e_k^⊥`: `P_- = g_k⁻¹ * P_+ * g_k ∈ boundedNegSubgroup`
        have hconj : (D.eval τ₄)⁻¹ * D.eval τ₃ =
            (initWallElem hB₀ hU (L + 1) k)⁻¹ * ((D.eval τ₁)⁻¹ * D.eval τ₂) *
              initWallElem hB₀ hU (L + 1) k := by
          have h4 := diagram_initWall_eq D (by omega) k h14
          have h3 := diagram_initWall_eq D (by omega) k h23
          have hd4 : D.eval τ₄ = D.eval τ₁ * initWallElem hB₀ hU (L + 1) k := by
            rw [← h4]; group
          have hd3 : D.eval τ₃ = D.eval τ₂ * initWallElem hB₀ hU (L + 1) k := by
            rw [← h3]; group
          rw [hd4, hd3]; group
        have hpNeg_mem : (D.eval τ₄)⁻¹ * D.eval τ₃ ∈ boundedNegSubgroup hB₀ hU k := by
          rw [hconj]
          exact conj_initWallElem_inv_mem_boundedNeg hB₀ hU k hpPos_mem
        -- Factor `P_- = B * Z` along `pNeg` to extract the top-degree `a₀`-crossing
        set c := (logMap ((D.eval σ₁)⁻¹ * D.eval σ₂)).coeff n
        obtain ⟨B, Z, hBZ, hB, _, _, hZ_mem⟩ := path_factor_halfspace (boundedNegPred B₀ k)
          (fun _ _ ha hb ↦ boundedNegPred_add ha hb) (fun _ _ h ↦ boundedNegPred_smul_iff h)
          hadj.1 hnb hr_eq c
          (fun x y hx hy hxy ↦
            halfspace_const_top_crossing hL k false (boundedNegPred B₀ k)
              (fun _ _ ha hb ↦ boundedNegPred_add ha hb) (initWallElem hB₀ hU (L + 1) k)⁻¹
              hIH_neg' hadj.1 hne hn_deg hnb_n hr_eq hxy hadj
              (sign_single_of_inCone hek false hx) hs₁)
          (fun b _ hnb_b x y hx hy hxy ↦
            htr_neg hnb_b hxy (sign_single_of_inCone hek false hx)
              (sign_single_of_inCone hek false hy))
          pNeg hndNeg
        have hZ_in : Z ∈ boundedNegSubgroup hB₀ hU k := by
          have heq : Z = B⁻¹ * ((D.eval τ₄)⁻¹ * D.eval τ₃) := by rw [hBZ]; group
          rw [heq]
          exact (boundedNegSubgroup hB₀ hU k).mul_mem
            ((boundedNegSubgroup hB₀ hU k).inv_mem hB) hpNeg_mem
        have hZ0 : (logMap Z).coeff n = 0 := by
          by_contra hne_z; exact hnb_n (hZ_in n hne_z)
        rcases hZ_mem haNeg with hc0 | hc0
        · exact hnz (hc0.symm.trans hZ0)
        · exact hnz (by linarith)
      -- Assemble both half-space invariants at `L + 1`
      have hpos_next : ∀ σ : Chamber (primVecs I (L + 1)) d, σ.sign (Pi.single k 1) = true →
          D.eval σ ∈ boundedPosSubgroup hB₀ hU k := by
        intro σ hσ
        set σ₀ := posChamber (primVecs I (L + 1)) d hB₀.pos primVecs_ne_zero
        have hσ₀ : σ₀.sign (Pi.single k 1) = true :=
          posChamber_sign hB₀.pos primVecs_ne_zero hek
        obtain ⟨p, -, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
          (inCone_single_of_sign hek true hσ₀) (inCone_single_of_sign hek true hσ)
        have hmul : D.eval σ = D.eval σ₀ * ((D.eval σ₀)⁻¹ * D.eval σ) := by group
        rw [hmul, ← pathProd_telescoping D.eval p, D.eval_pos, one_mul]
        have hwalk : ∀ {x y : Chamber (primVecs I (L + 1)) d}
            (q : ChamberPath (primVecs I (L + 1)) d
              {if true then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1)} x y),
            pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) q ∈ boundedPosSubgroup hB₀ hU k := by
          intro x y q
          induction q with
          | nil _ _ => exact (boundedPosSubgroup hB₀ hU k).one_mem
          | cons h₁ hadj rest ihp =>
            rename_i u v _ a
            simp only [pathProd_cons]
            have hs1 := sign_single_of_inCone hek true h₁
            have hs2 := sign_single_of_inCone hek true rest.start_inCone
            have hane : a ≠ Pi.single k 1 := by
              rintro rfl
              rcases hadj with h | h
              · rw [h.2.1] at hs1; rw [h.2.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
              · rw [h.2.2.1] at hs1; rw [h.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
            have hstep : (D.eval u)⁻¹ * D.eval v ∈ boundedPosSubgroup hB₀ hU k := by
              by_cases hba : boundedPosPred B₀ k a
              · exact raySubgroup_le_boundedPosSubgroup hB₀ hU k hba (D.wall_mem_symm hadj)
              · have heq1 : (D.eval u)⁻¹ * D.eval v = 1 := by
                  rcases lt_or_ge (-pStar B₀ (toIntVec a) k) 0 with hlt | hge
                  · rcases hadj with h | h
                    · exact hclaim1b hane hba hlt h hs1
                    · rw [show (D.eval u)⁻¹ * D.eval v = ((D.eval v)⁻¹ * D.eval u)⁻¹ by group,
                        hclaim1b hane hba hlt h hs2, inv_one]
                  · rcases hadj with h | h
                    · exact hclaim1a hane hba hge h hs1
                    · rw [show (D.eval u)⁻¹ * D.eval v = ((D.eval v)⁻¹ * D.eval u)⁻¹ by group,
                        hclaim1a hane hba hge h hs2, inv_one]
                rw [heq1]; exact (boundedPosSubgroup hB₀ hU k).one_mem
            exact (boundedPosSubgroup hB₀ hU k).mul_mem hstep ihp
        exact hwalk p
      have hneg_next : ∀ σ : Chamber (primVecs I (L + 1)) d, σ.sign (Pi.single k 1) = false →
          (initWallElem hB₀ hU (L + 1) k)⁻¹ * D.eval σ ∈ boundedNegSubgroup hB₀ hU k := by
        intro σ hσ
        obtain ⟨σk, hadjk⟩ := exists_adjacent_posChamber_single hB₀.pos (by omega : 1 ≤ L + 1) k
        have hσk_val : D.eval σk = initWallElem hB₀ hU (L + 1) k := by
          have h := diagram_initWall_eq D (by omega) k hadjk
          rwa [D.eval_pos, inv_one, one_mul] at h
        obtain ⟨p, -, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
          (inCone_single_of_sign hek false hadjk.2.2.1) (inCone_single_of_sign hek false hσ)
        have hmul : (initWallElem hB₀ hU (L + 1) k)⁻¹ * D.eval σ = (D.eval σk)⁻¹ * D.eval σ := by
          rw [hσk_val]
        rw [hmul, ← pathProd_telescoping D.eval p]
        have hwalk : ∀ {x y : Chamber (primVecs I (L + 1)) d}
            (q : ChamberPath (primVecs I (L + 1)) d
              {if false then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1)} x y),
            pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) q ∈ boundedNegSubgroup hB₀ hU k := by
          intro x y q
          induction q with
          | nil _ _ => exact (boundedNegSubgroup hB₀ hU k).one_mem
          | cons h₁ hadj rest ihp =>
            rename_i u v _ a
            simp only [pathProd_cons]
            have hs1 := sign_single_of_inCone hek false h₁
            have hs2 := sign_single_of_inCone hek false rest.start_inCone
            have hane : a ≠ Pi.single k 1 := by
              rintro rfl
              rcases hadj with h | h
              · rw [h.2.1] at hs1; rw [h.2.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
              · rw [h.2.2.1] at hs1; rw [h.2.1] at hs2; exact Bool.noConfusion (hs1.trans hs2.symm)
            have hstep : (D.eval u)⁻¹ * D.eval v ∈ boundedNegSubgroup hB₀ hU k := by
              by_cases hba : boundedNegPred B₀ k a
              · exact raySubgroup_le_boundedNegSubgroup hB₀ hU k hba (D.wall_mem_symm hadj)
              · have heq1 : (D.eval u)⁻¹ * D.eval v = 1 := by
                  rcases le_or_gt (-pStar B₀ (toIntVec a) k) 0 with hle | hgt
                  · rcases hadj with h | h
                    · exact hclaim2a hane hba hle h hs1
                    · rw [show (D.eval u)⁻¹ * D.eval v = ((D.eval v)⁻¹ * D.eval u)⁻¹ by group,
                        hclaim2a hane hba hle h hs2, inv_one]
                  · rcases hadj with h | h
                    · exact hclaim2b hane hba hgt h hs1
                    · rw [show (D.eval u)⁻¹ * D.eval v = ((D.eval v)⁻¹ * D.eval u)⁻¹ by group,
                        hclaim2b hane hba hgt h hs2, inv_one]
                rw [heq1]; exact (boundedNegSubgroup hB₀ hU k).one_mem
            exact (boundedNegSubgroup hB₀ hU k).mul_mem hstep ihp
        exact hwalk p
      exact ⟨hpos_next, hneg_next⟩

/-- For `1 ≤ L`, `canonicalDiagram` evaluates inside `boundedPosSubgroup` on `H_{e_k}^+`. -/
theorem canonicalDiagram_mem_boundedPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L : ℕ} (hL : 1 ≤ L)
    {σ : Chamber (primVecs I L) d} (hσ : σ.sign (Pi.single k 1) = true) :
    (canonicalDiagram hB₀ hU L).eval σ ∈ boundedPosSubgroup hB₀ hU k :=
  (canonicalDiagram_bounded_pair hB₀ hU k L hL).1 σ hσ

/-- For `1 ≤ L`, `(initWallElem hB₀ hU L k)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ` lies in
`boundedNegSubgroup hB₀ hU k` whenever `σ.sign (Pi.single k 1) = false`. -/
theorem canonicalDiagram_mem_boundedNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L : ℕ} (hL : 1 ≤ L)
    {σ : Chamber (primVecs I L) d} (hσ : σ.sign (Pi.single k 1) = false) :
    (initWallElem hB₀ hU L k)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ ∈
      boundedNegSubgroup hB₀ hU k :=
  (canonicalDiagram_bounded_pair hB₀ hU k L hL).2 σ hσ

/-- For `1 ≤ L`, walls `a ≠ e_k` failing `boundedPosPred` have crossing `1` on `H_{e_k}^+`. -/
theorem canonicalDiagram_wall_eq_one_of_not_boundedPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L : ℕ} (hL : 1 ≤ L)
    {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hadj : Adjacent (primVecs I L) d a σ₁ σ₂) (hne : a ≠ Pi.single k 1)
    (hσ : σ₁.sign (Pi.single k 1) = true) (hnb : ¬ boundedPosPred B₀ k a) :
    ((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂ = 1 := by
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  have hσ₂ : σ₂.sign (Pi.single k 1) = true := by
    rw [← hadj.2.2.2 (Pi.single k 1) hek hne.symm]; exact hσ
  have hb := (boundedPosSubgroup hB₀ hU k).mul_mem
    ((boundedPosSubgroup hB₀ hU k).inv_mem (canonicalDiagram_mem_boundedPos hB₀ hU k hL hσ))
    (canonicalDiagram_mem_boundedPos hB₀ hU k hL hσ₂)
  exact eq_one_of_mem_ray_and_boundedPos hB₀ hU k hnb
    ((canonicalDiagram hB₀ hU L).wall_mem hadj) hb

/-- For `1 ≤ L`, walls `a ≠ e_k` failing `boundedNegPred` have crossing `1` on `H_{e_k}^-`. -/
theorem canonicalDiagram_wall_eq_one_of_not_boundedNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) {L : ℕ} (hL : 1 ≤ L)
    {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hadj : Adjacent (primVecs I L) d a σ₁ σ₂) (hne : a ≠ Pi.single k 1)
    (hσ : σ₁.sign (Pi.single k 1) = false) (hnb : ¬ boundedNegPred B₀ k a) :
    ((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂ = 1 := by
  have hek : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  have hσ₂ : σ₂.sign (Pi.single k 1) = false := by
    rw [← hadj.2.2.2 (Pi.single k 1) hek hne.symm]; exact hσ
  have hrew : ((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂ =
      ((initWallElem hB₀ hU L k)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ *
        ((initWallElem hB₀ hU L k)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂) := by group
  have hb : ((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ * (canonicalDiagram hB₀ hU L).eval σ₂ ∈
      boundedNegSubgroup hB₀ hU k := by
    rw [hrew]
    exact (boundedNegSubgroup hB₀ hU k).mul_mem
      ((boundedNegSubgroup hB₀ hU k).inv_mem (canonicalDiagram_mem_boundedNeg hB₀ hU k hL hσ))
      (canonicalDiagram_mem_boundedNeg hB₀ hU k hL hσ₂)
  exact eq_one_of_mem_ray_and_boundedNeg hB₀ hU k hnb
    ((canonicalDiagram hB₀ hU L).wall_mem hadj) hb

end BoundedDegreeSection

end TauCeti
