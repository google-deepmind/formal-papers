module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.Analysis.BooleanFunction.OneSidedSensitivity
import Mathlib.Data.Fintype.Perm

/-!
# Coordinate Splitting, Antipodal Switch Bounds, and the Directed Talagrand Inequality

Single-coordinate and listwise monotonicity-sorting switch operators, Hamming contractivity, the
in-place Khot–Minzer–Safra coordinate-splitting operator on $\Omega_{\iota \oplus \iota}$ bounding
expected antipodal switch disagreement by expected square-root negative sensitivity, and the
directed Talagrand inequality via strong dimension induction on average random-order switch
distance under standard Lean axioms.

## Main declarations

- `BooleanFunction.coordSwitch`, `BooleanFunction.boolDist_coordSwitch_eq`,
  `BooleanFunction.boolDist_coordSwitch_le`, `BooleanFunction.switchList`: single-coordinate and
  iterated monotonicity-sorting switch operators and Hamming contractivity.
- `BooleanFunction.boolDist_switchList_antipodal_le`: Khot–Minzer–Safra antipodal switch
  disagreement bound $\mathbb{E}_s[\mathrm{dist}(S_{L|_s} f, S_{L|_{\bar{s}}} f)] \le
  32\,\mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$.
- `BooleanFunction.one_over_320_directed_talagrand_sensitivity`: quantitative directed Talagrand
  inequality $\frac{1}{320}\,\varepsilon(f) \le \mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$.
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Coordinate Switch Operator and Khot–Minzer–Safra In-Place Split Bound -/

section SplitOperator

/-- Coordinate switch (monotonicity-sorting) operator $S_i$ along coordinate $i \in \iota$,
sorting the fiber $\{x_{i \mapsto \mathrm{false}}, x_{i \mapsto \mathrm{true}}\}$ so that the lower
endpoint receives $h(x_{i \mapsto 0}) \wedge h(x_{i \mapsto 1})$ and the upper endpoint receives
$h(x_{i \mapsto 0}) \vee h(x_{i \mapsto 1})$. -/
@[expose]
def coordSwitch {ι : Type*} (i : ι) (h : (ι → Bool) → Bool) (x : ι → Bool) : Bool :=
  by classical exact (cond (x i)
    (h (Function.update x i false) || h (Function.update x i true))
    (h (Function.update x i false) && h (Function.update x i true)))

/-- Definitional unfolding of `BooleanFunction.coordSwitch`. -/
lemma coordSwitch_def {ι : Type*} (i : ι) (h : (ι → Bool) → Bool) (x : ι → Bool) :
    coordSwitch i h x =
      (by classical exact (cond (x i)
        (h (Function.update x i false) || h (Function.update x i true))
        (h (Function.update x i false) && h (Function.update x i true)))) := rfl

private lemma update_congr_dec_ds {ι : Type*} [DecidableEq ι] (x : Ω[ι]) (i : ι) (b : Bool) :
    (@Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) x i b) = Function.update x i b := by
  convert rfl

/-- Explicit evaluation of `BooleanFunction.coordSwitch` under `[DecidableEq ι]`. -/
@[simp, grind =]
lemma coordSwitch_apply {ι : Type*} [DecidableEq ι] (i : ι) (h : (ι → Bool) → Bool)
    (x : ι → Bool) :
    coordSwitch i h x =
      cond (x i) (h (Function.update x i false) || h (Function.update x i true))
        (h (Function.update x i false) && h (Function.update x i true)) := by
  rw [coordSwitch_def, update_congr_dec_ds, update_congr_dec_ds]

private lemma flipCoord_update_false_ds {ι : Type*} [DecidableEq ι] (i : ι) (x : Ω[ι]) :
    flipCoord i (Function.update x i false) = Function.update x i true := by
  ext j; rw [flipCoord_apply]; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

private lemma flipCoord_update_comm_ds {ι : Type*} [DecidableEq ι] {i j : ι} (hij : j ≠ i)
    (x : Ω[ι]) (b : Bool) :
    flipCoord j (Function.update x i b) = Function.update (flipCoord j x) i b := by
  ext k
  by_cases hkj : k = j
  · subst hkj; rw [flipCoord_same, Function.update_of_ne hij, Function.update_of_ne hij,
      flipCoord_same]
  · rw [flipCoord_of_ne _ hkj]
    by_cases hki : k = i <;> [subst hki; skip] <;> simp [*, flipCoord_of_ne x hkj]

/-- Normalized Hamming distance from $h$ to `coordSwitch i h` equals `negCoordInf i h`. -/
theorem boolDist_coordSwitch_eq {ι : Type*} [Fintype ι] (i : ι) (h : (ι → Bool) → Bool) :
    boolDist h (coordSwitch i h) = negCoordInf i h := by
  classical
  rw [boolDist_eq_cubeExpect_ne, negCoordInf_eq_two_mul_cubeExpect, ← cubeExpect_smul,
    cubeExpect_split_coord i,
    cubeExpect_split_coord i (fun x ↦ 2 * if i ∈ negSensitiveCoords h x then (1 : ℝ) else 0)]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  simp only [coordSwitch_apply, Function.update_self, Function.update_idem,
    mem_negSensitiveCoords_iff_eq, flipCoord_update_false_ds]
  cases h (Function.update x i false) <;> cases h (Function.update x i true) <;> norm_num

/-- **Hamming Contractivity of `BooleanFunction.coordSwitch`**: sorting any coordinate $i \in \iota$
never increases the normalized Hamming distance between two Boolean functions. -/
theorem boolDist_coordSwitch_le {ι : Type*} [Fintype ι] (i : ι) (g₁ g₂ : (ι → Bool) → Bool) :
    boolDist (coordSwitch i g₁) (coordSwitch i g₂) ≤ boolDist g₁ g₂ := by
  classical
  rw [boolDist_eq_cubeExpect_ne, boolDist_eq_cubeExpect_ne, cubeExpect_split_coord i,
    cubeExpect_split_coord i (fun x ↦ if g₁ x ≠ g₂ x then (1 : ℝ) else 0)]
  refine cubeExpect_mono fun x ↦ ?_
  simp only [coordSwitch_apply, Function.update_self, Function.update_idem]
  cases g₁ (Function.update x i false) <;> cases g₁ (Function.update x i true) <;>
    cases g₂ (Function.update x i false) <;> cases g₂ (Function.update x i true) <;> norm_num

private lemma negCoordInf_coordSwitch_same {ι : Type*} [Fintype ι] (i : ι) (h : Ω[ι] → Bool) :
    negCoordInf i (coordSwitch i h) = 0 := by
  classical
  rw [negCoordInf_eq_two_mul_cubeExpect, cubeExpect_split_coord i]
  have hpt : (fun x : Ω[ι] ↦
      ((if i ∈ negSensitiveCoords (coordSwitch i h) (Function.update x i false) then (1 : ℝ)
        else 0) +
       (if i ∈ negSensitiveCoords (coordSwitch i h) (Function.update x i true) then (1 : ℝ)
        else 0)) / 2) = fun _ ↦ 0 := funext fun x ↦ by
    have hu_tf : Function.update (Function.update x i true) i false = Function.update x i false :=
      funext fun j ↦ by by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
    simp only [mem_negSensitiveCoords_iff_eq, flipCoord_update_false_ds,
      coordSwitch_apply, Function.update_self, Function.update_idem, hu_tf]
    cases h (Function.update x i false) <;> cases h (Function.update x i true) <;> norm_num
  rw [hpt, cubeExpect_const, mul_zero]

private lemma negCoordInf_coordSwitch_le {ι : Type*} [Fintype ι] (i j : ι) (h : Ω[ι] → Bool) :
    negCoordInf j (coordSwitch i h) ≤ negCoordInf j h := by
  classical
  by_cases hij : j = i
  · subst hij; rw [negCoordInf_coordSwitch_same]; exact negCoordInf_nonneg j h
  · rw [negCoordInf_eq_two_mul_cubeExpect, negCoordInf_eq_two_mul_cubeExpect]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [cubeExpect_split_coord i,
      cubeExpect_split_coord i (fun x ↦ if j ∈ negSensitiveCoords h x then (1 : ℝ) else 0)]
    refine cubeExpect_mono fun x ↦ ?_
    simp only [mem_negSensitiveCoords_iff_eq, Function.update_of_ne hij,
      flipCoord_update_comm_ds hij]
    by_cases hxj : x j = false
    · simp only [hxj, true_and, coordSwitch_apply, Function.update_self, Function.update_idem]
      cases h (Function.update x i false) <;> cases h (Function.update x i true) <;>
        cases h (Function.update (flipCoord j x) i false) <;>
        cases h (Function.update (flipCoord j x) i true) <;> norm_num
    · simp [hxj]

private lemma coordSwitch_eq_self_of_negCoordInf_eq_zero {ι : Type*} [Fintype ι]
    {i : ι} {h : Ω[ι] → Bool} (h0 : negCoordInf i h = 0) : coordSwitch i h = h :=
  (boolDist_eq_zero_iff.mp ((boolDist_coordSwitch_eq i h).trans h0)).symm

/-- Iterated coordinate switch operator $S_L := S_{i_k} \circ \cdots \circ S_{i_1}$ applying
`BooleanFunction.coordSwitch` from left to right along $L : \mathrm{List}\,\iota$. -/
@[expose]
def switchList {ι : Type*} (L : List ι) (h : (ι → Bool) → Bool) : (ι → Bool) → Bool :=
  L.foldl (fun g i ↦ coordSwitch i g) h

/-- Definitional unfolding of `BooleanFunction.switchList`. -/
lemma switchList_def {ι : Type*} (L : List ι) (h : (ι → Bool) → Bool) :
    switchList L h = L.foldl (fun g i ↦ coordSwitch i g) h := rfl

@[simp]
private lemma switchList_nil {ι : Type*} (h : Ω[ι] → Bool) : switchList [] h = h := rfl

@[simp]
private lemma switchList_cons {ι : Type*} (i : ι) (L : List ι) (h : Ω[ι] → Bool) :
    switchList (i :: L) h = switchList L (coordSwitch i h) := rfl

private lemma switchList_append {ι : Type*} (L₁ L₂ : List ι) (h : Ω[ι] → Bool) :
    switchList (L₁ ++ L₂) h = switchList L₂ (switchList L₁ h) :=
  List.foldl_append

private lemma negCoordInf_switchList_le {ι : Type*} [Fintype ι] (L : List ι) (j : ι)
    (h : Ω[ι] → Bool) : negCoordInf j (switchList L h) ≤ negCoordInf j h := by
  induction L generalizing h with
  | nil => exact le_rfl
  | cons i L ih => exact (ih (coordSwitch i h)).trans (negCoordInf_coordSwitch_le i j h)

private lemma negCoordInf_switchList_eq_zero_of_mem {ι : Type*} [Fintype ι] {L : List ι} {j : ι}
    (hj : j ∈ L) (h : Ω[ι] → Bool) : negCoordInf j (switchList L h) = 0 := by
  induction L generalizing h with
  | nil => cases hj
  | cons i L ih =>
    rcases List.mem_cons.mp hj with rfl | hjL
    · exact le_antisymm
        ((negCoordInf_switchList_le L j (coordSwitch j h)).trans_eq
          (negCoordInf_coordSwitch_same j h))
        (negCoordInf_nonneg j _)
    · exact ih hjL (coordSwitch i h)

private lemma boolDist_switchList_le {ι : Type*} [Fintype ι] (L : List ι) (g₁ g₂ : Ω[ι] → Bool) :
    boolDist (switchList L g₁) (switchList L g₂) ≤ boolDist g₁ g₂ := by
  induction L generalizing g₁ g₂ with
  | nil => exact le_rfl
  | cons i L ih => exact (ih _ _).trans (boolDist_coordSwitch_le i g₁ g₂)

private lemma switchList_eq_self_of_forall_mem {ι : Type*} [Fintype ι] {L : List ι}
    {g : Ω[ι] → Bool} (h0 : ∀ i ∈ L, negCoordInf i g = 0) : switchList L g = g := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [switchList_cons, coordSwitch_eq_self_of_negCoordInf_eq_zero (h0 i List.mem_cons_self)]
    exact ih fun j hj ↦ h0 j (List.mem_cons_of_mem i hj)

private lemma switchList_idem {ι : Type*} [Finite ι] (L : List ι) (h : Ω[ι] → Bool) :
    switchList L (switchList L h) = switchList L h := by
  cases nonempty_fintype ι
  exact switchList_eq_self_of_forall_mem fun _ hi ↦ negCoordInf_switchList_eq_zero_of_mem hi h

private def splitFiberPt {ι : Type*} [DecidableEq ι] (i : ι) (z : Ω[ι ⊕ ι]) (a b : Bool) :
    Ω[ι ⊕ ι] :=
  Function.update (Function.update z (Sum.inr i) b) (Sum.inl i) a

private def splitPair {ι : Type*} [DecidableEq ι] (i : ι) (H : Ω[ι ⊕ ι] → Bool)
    (z : Ω[ι ⊕ ι]) : Bool :=
  let h₀ := H (splitFiberPt i z false false)
  let h₁ := H (splitFiberPt i z true false)
  match z (Sum.inl i), z (Sum.inr i) with
  | false, false => h₀
  | true, true => h₁
  | false, true => h₀ && h₁
  | true, false => h₀ || h₁

private lemma splitFiberPt_splitFiberPt {ι : Type*} [DecidableEq ι] (i : ι) (z : Ω[ι ⊕ ι])
    (a b c d : Bool) :
    splitFiberPt i (splitFiberPt i z a b) c d = splitFiberPt i z c d := by
  ext q; rcases q with k | k <;> by_cases hk : k = i
  · subst hk; simp [splitFiberPt]
  · simp [splitFiberPt, hk]
  · subst hk; simp [splitFiberPt]
  · simp [splitFiberPt, hk]

private lemma splitFiberPt_update_other {ι : Type*} [DecidableEq ι] (i : ι) {q : ι ⊕ ι}
    (hq1 : q ≠ Sum.inl i) (hq2 : q ≠ Sum.inr i) (z : Ω[ι ⊕ ι]) (v a b : Bool) :
    splitFiberPt i (Function.update z q v) a b = Function.update (splitFiberPt i z a b) q v := by
  dsimp [splitFiberPt]
  rw [Function.update_comm hq2, Function.update_comm hq1]

private lemma splitFiberPt_flipCoord_other {ι : Type*} [DecidableEq ι] (i : ι) {q : ι ⊕ ι}
    (hq1 : q ≠ Sum.inl i) (hq2 : q ≠ Sum.inr i) (z : Ω[ι ⊕ ι]) (a b : Bool) :
    splitFiberPt i (flipCoord q z) a b = flipCoord q (splitFiberPt i z a b) := by
  ext r
  by_cases hrq : r = q
  · subst hrq; simp [splitFiberPt, hq1, hq2]
  · by_cases hr1 : r = Sum.inl i
    · subst hr1; simp [splitFiberPt, flipCoord_of_ne _ hrq]
    · by_cases hr2 : r = Sum.inr i
      · subst hr2; simp [splitFiberPt, hr1, flipCoord_of_ne _ hrq]
      · simp [splitFiberPt, hr1, hr2, flipCoord_of_ne _ hrq]

private lemma sqrt_union_add_sqrt_inter_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    Real.sqrt ((A ∪ B).card : ℝ) + Real.sqrt ((A ∩ B).card : ℝ) ≤
      Real.sqrt (A.card : ℝ) + Real.sqrt (B.card : ℝ) := by
  let u : ℝ := ((A ∪ B).card : ℝ)
  let v : ℝ := ((A ∩ B).card : ℝ)
  let a : ℝ := (A.card : ℝ)
  let b : ℝ := (B.card : ℝ)
  have hu_nn : 0 ≤ u := Nat.cast_nonneg _
  have hv_nn : 0 ≤ v := Nat.cast_nonneg _
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have hb_nn : 0 ≤ b := Nat.cast_nonneg _
  have hsum : u + v = a + b := by
    dsimp [u, v, a, b]; exact_mod_cast Finset.card_union_add_card_inter A B
  have hva : v ≤ a := by dsimp [v, a]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hvb : v ≤ b := by dsimp [v, b]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hprod : u * v ≤ a * b := by
    have hdiff : a * b - u * v = (a - v) * (b - v) := by
      have hu_eq : u = a + b - v := by linarith
      rw [hu_eq]; ring
    nlinarith
  have hsqrt_prod : Real.sqrt u * Real.sqrt v ≤ Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_mul hu_nn, ← Real.sqrt_mul ha_nn]; exact Real.sqrt_le_sqrt hprod
  have hsq : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    calc (Real.sqrt u + Real.sqrt v) ^ 2
        = u + v + 2 * (Real.sqrt u * Real.sqrt v) := by
          rw [add_sq, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]; ring
      _ ≤ a + b + 2 * (Real.sqrt a * Real.sqrt b) := by linarith
      _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by
          rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; ring
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

private lemma cubeExpect_sqrt_negSensitivity_splitPair_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {H : Ω[ι ⊕ ι] → Bool}
    (hindep : ∀ (z : Ω[ι ⊕ ι]) (b : Bool), H (Function.update z (Sum.inr i) b) = H z) :
    cubeExpect (fun z ↦ Real.sqrt (negSensitivity (splitPair i H) z : ℝ)) ≤
      cubeExpect (fun z ↦ Real.sqrt (negSensitivity H z : ℝ)) := by
  let fG : Ω[ι ⊕ ι] → ℝ := fun z ↦ Real.sqrt (negSensitivity (splitPair i H) z : ℝ)
  let fH : Ω[ι ⊕ ι] → ℝ := fun z ↦ Real.sqrt (negSensitivity H z : ℝ)
  rw [cubeExpect_split_coord (Sum.inl i) fG, cubeExpect_split_coord (Sum.inl i) fH]
  conv_lhs => rw [cubeExpect_split_coord (Sum.inr i)]
  conv_rhs => rw [cubeExpect_split_coord (Sum.inr i)]
  refine cubeExpect_mono fun z ↦ ?_
  have hpt (a b : Bool) :
      Function.update (Function.update z (Sum.inr i) b) (Sum.inl i) a = splitFiberPt i z a b := rfl
  simp only [update_congr_dec_ds, fG, fH, hpt]
  clear hpt
  let A : Finset (ι ⊕ ι) := Finset.univ.filter (fun q ↦
    q ≠ Sum.inl i ∧ q ≠ Sum.inr i ∧ z q = false ∧
      H (splitFiberPt i z false false) = true ∧
      H (flipCoord q (splitFiberPt i z false false)) = false)
  let B : Finset (ι ⊕ ι) := Finset.univ.filter (fun q ↦
    q ≠ Sum.inl i ∧ q ≠ Sum.inr i ∧ z q = false ∧
      H (splitFiberPt i z true false) = true ∧
      H (flipCoord q (splitFiberPt i z true false)) = false)
  let h₀ : Bool := H (splitFiberPt i z false false)
  let h₁ : Bool := H (splitFiberPt i z true false)
  have hH_val : ∀ (a b : Bool), H (splitFiberPt i z a b) = H (splitFiberPt i z a false) :=
    fun a b ↦ by
      dsimp [splitFiberPt]
      rw [Function.update_comm Sum.inr_ne_inl, hindep,
        Function.update_comm Sum.inr_ne_inl, hindep]
  have hH_flip_other : ∀ {q : ι ⊕ ι}, q ≠ Sum.inl i → q ≠ Sum.inr i → ∀ (a b : Bool),
      H (flipCoord q (splitFiberPt i z a b)) = H (flipCoord q (splitFiberPt i z a false)) :=
    fun hq1 hq2 a b ↦ by
      rw [← splitFiberPt_flipCoord_other i hq1 hq2, ← splitFiberPt_flipCoord_other i hq1 hq2]
      dsimp [splitFiberPt]
      rw [Function.update_comm Sum.inr_ne_inl, hindep,
        Function.update_comm Sum.inr_ne_inl, hindep]
  have hH_true : ∀ b : Bool, negSensitivity H (splitFiberPt i z true b) = B.card := fun b ↦ by
    rw [negSensitivity_def]; congr 1; ext q
    rw [mem_negSensitiveCoords_iff_eq]
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hq1 : q = Sum.inl i
    · subst hq1; simp [splitFiberPt]
    · by_cases hq2 : q = Sum.inr i
      · subst hq2
        have hfl : H (flipCoord (Sum.inr i) (splitFiberPt i z true b)) =
            H (splitFiberPt i z true b) := by
          have heq : flipCoord (Sum.inr i) (splitFiberPt i z true b) =
              Function.update (splitFiberPt i z true b) (Sum.inr i) (!b) := by
            ext r; by_cases hr : r = Sum.inr i
            · subst hr; simp [splitFiberPt]
            · simp [splitFiberPt, hr, flipCoord_of_ne _ hr]
          rw [heq, hindep]
        rw [hfl]; simp
      · have hzq : splitFiberPt i z true b q = z q := by simp [splitFiberPt, hq1, hq2]
        rw [hzq, hH_val true b, hH_flip_other hq1 hq2 true b]; tauto
  have hH_false : ∀ b : Bool, negSensitivity H (splitFiberPt i z false b) =
      A.card + (if h₀ = true ∧ h₁ = false then 1 else 0) := fun b ↦ by
    rw [negSensitivity_def]
    have hset : negSensitiveCoords H (splitFiberPt i z false b) =
        if h₀ = true ∧ h₁ = false then insert (Sum.inl i) A else A := by
      ext q; rw [mem_negSensitiveCoords_iff_eq]
      by_cases hq1 : q = Sum.inl i
      · subst hq1
        have hfl_inl : flipCoord (Sum.inl i) (splitFiberPt i z false b) =
            splitFiberPt i z true b := by
          ext r; by_cases hr : r = Sum.inl i
          · subst hr; simp [splitFiberPt]
          · simp [splitFiberPt, hr, flipCoord_of_ne _ hr]
        have hnA : (Sum.inl i : ι ⊕ ι) ∉ A := by simp [A]
        rw [show splitFiberPt i z false b (Sum.inl i) = false by simp [splitFiberPt],
          hfl_inl, hH_val false b, hH_val true b]
        dsimp [h₀, h₁]; split_ifs with hc <;> simp [hc, hnA]
      · by_cases hq2 : q = Sum.inr i
        · subst hq2
          have hfl : H (flipCoord (Sum.inr i) (splitFiberPt i z false b)) =
              H (splitFiberPt i z false b) := by
            have heq : flipCoord (Sum.inr i) (splitFiberPt i z false b) =
                Function.update (splitFiberPt i z false b) (Sum.inr i) (!b) := by
              ext r; by_cases hr : r = Sum.inr i
              · subst hr; simp [splitFiberPt]
              · simp [splitFiberPt, hr, flipCoord_of_ne _ hr]
            rw [heq, hindep]
          have hnA : (Sum.inr i : ι ⊕ ι) ∉ A := by simp [A]
          rw [hfl]; split_ifs <;> simp [hq1, hnA]
        · have hzq : splitFiberPt i z false b q = z q := by simp [splitFiberPt, hq1, hq2]
          rw [hzq, hH_val false b, hH_flip_other hq1 hq2 false b]
          split_ifs with hc <;> simp [Finset.mem_insert, A, hq1, hq2]
    rw [hset]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (by simp [A]), add_comm]
    · simp
  have hG_eval : ∀ a b : Bool, splitPair i H (splitFiberPt i z a b) =
      match a, b with
      | false, false => h₀
      | true, true => h₁
      | false, true => h₀ && h₁
      | true, false => h₀ || h₁ := fun a b ↦ by
    dsimp [splitPair, h₀, h₁]
    rw [splitFiberPt_splitFiberPt, splitFiberPt_splitFiberPt]
    have h1 : splitFiberPt i z a b (Sum.inl i) = a := by simp [splitFiberPt]
    have h2 : splitFiberPt i z a b (Sum.inr i) = b := by simp [splitFiberPt, Sum.inr_ne_inl]
    rw [h1, h2]
  have hG_not_inl : ∀ a b : Bool,
      (Sum.inl i : ι ⊕ ι) ∉ negSensitiveCoords (splitPair i H) (splitFiberPt i z a b) :=
    fun a b ↦ by
      rw [mem_negSensitiveCoords_iff_eq]
      cases a
      · have hfl : flipCoord (Sum.inl i) (splitFiberPt i z false b) =
            splitFiberPt i z true b := by
          ext r; by_cases hr : r = Sum.inl i
          · subst hr; simp [splitFiberPt]
          · simp [splitFiberPt, hr, flipCoord_of_ne _ hr]
        have hzinl : splitFiberPt i z false b (Sum.inl i) = false := by simp [splitFiberPt]
        rw [hzinl, hfl, hG_eval false b, hG_eval true b]
        cases b <;> cases h₀ <;> cases h₁ <;> decide
      · simp [splitFiberPt]
  have hG_inr_iff : ∀ a b : Bool,
      (Sum.inr i : ι ⊕ ι) ∈ negSensitiveCoords (splitPair i H) (splitFiberPt i z a b) ↔
        b = false ∧ h₀ = true ∧ h₁ = false := fun a b ↦ by
    rw [mem_negSensitiveCoords_iff_eq]
    cases b
    · have hfl : flipCoord (Sum.inr i) (splitFiberPt i z a false) =
          splitFiberPt i z a true := by
        ext r; by_cases hr : r = Sum.inr i
        · subst hr; simp [splitFiberPt, Sum.inr_ne_inl]
        · by_cases hr1 : r = Sum.inl i
          · subst hr1; simp [splitFiberPt, flipCoord_of_ne _ hr]
          · simp [splitFiberPt, hr1, hr, flipCoord_of_ne _ hr]
      have hzinr : splitFiberPt i z a false (Sum.inr i) = false := by
        simp [splitFiberPt, Sum.inr_ne_inl]
      rw [hzinr, hfl, hG_eval a false, hG_eval a true]
      cases a <;> cases h₀ <;> cases h₁ <;> decide
    · have hzinr : splitFiberPt i z a true (Sum.inr i) = true := by
        simp [splitFiberPt, Sum.inr_ne_inl]
      simp [hzinr]
  have hG_other : ∀ {q : ι ⊕ ι} (hq1 : q ≠ Sum.inl i) (hq2 : q ≠ Sum.inr i) (a b : Bool),
      splitPair i H (flipCoord q (splitFiberPt i z a b)) =
        match a, b with
        | false, false => H (flipCoord q (splitFiberPt i z false false))
        | true, true => H (flipCoord q (splitFiberPt i z true false))
        | false, true =>
            H (flipCoord q (splitFiberPt i z false false)) &&
              H (flipCoord q (splitFiberPt i z true false))
        | true, false =>
            H (flipCoord q (splitFiberPt i z false false)) ||
              H (flipCoord q (splitFiberPt i z true false)) := fun {q} hq1 hq2 a b ↦ by
    rw [← splitFiberPt_flipCoord_other i hq1 hq2]
    dsimp [splitPair]
    rw [splitFiberPt_splitFiberPt, splitFiberPt_splitFiberPt]
    have h1 : splitFiberPt i (flipCoord q z) a b (Sum.inl i) = a := by simp [splitFiberPt]
    have h2 : splitFiberPt i (flipCoord q z) a b (Sum.inr i) = b := by
      simp [splitFiberPt, Sum.inr_ne_inl]
    rw [h1, h2, splitFiberPt_flipCoord_other i hq1 hq2, splitFiberPt_flipCoord_other i hq1 hq2]
  rw [hH_false false, hH_false true, hH_true false, hH_true true]
  cases hh₀ : h₀ <;> cases hh₁ : h₁
  · have hzero : ∀ a b : Bool, negSensitivity (splitPair i H) (splitFiberPt i z a b) = 0 :=
      fun a b ↦ by
        rw [negSensitivity_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq; rw [mem_negSensitiveCoords_iff_eq, hG_eval a b] at hq
        cases a <;> cases b <;> simp [hh₀, hh₁] at hq
    simp only [hzero, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, Nat.cast_zero,
      Real.sqrt_zero]
    linarith [Real.sqrt_nonneg (A.card : ℝ), Real.sqrt_nonneg (B.card : ℝ)]
  · have hzero_f : ∀ b : Bool, negSensitivity (splitPair i H) (splitFiberPt i z false b) = 0 :=
      fun b ↦ by
        rw [negSensitivity_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq; rw [mem_negSensitiveCoords_iff_eq, hG_eval false b] at hq
        cases b <;> simp [hh₀] at hq
    have hle_t : ∀ b : Bool,
        negSensitivity (splitPair i H) (splitFiberPt i z true b) ≤ B.card := fun b ↦ by
      rw [negSensitivity_def]
      refine Finset.card_le_card fun q hq ↦ ?_
      have hq1 : q ≠ Sum.inl i := fun h ↦ hG_not_inl true b (h ▸ hq)
      have hq2 : q ≠ Sum.inr i := fun h ↦ by
        have hm := (hG_inr_iff true b).mp (h ▸ hq); simp [hh₀] at hm
      rw [mem_negSensitiveCoords_iff_eq] at hq
      have hzq : z q = false := by simpa [splitFiberPt, hq1, hq2] using hq.1
      have hfl := hq.2.2; rw [hG_other hq1 hq2 true b] at hfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₁, ?_⟩
      cases b <;> [exact (Bool.or_eq_false_iff.mp hfl).2; exact hfl]
    simp only [hzero_f, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, Nat.cast_zero,
      Real.sqrt_zero]
    have hs0 := Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_t false))
    have hs1 := Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_t true))
    have hA0 : 0 ≤ Real.sqrt (A.card : ℝ) := Real.sqrt_nonneg _
    linarith
  · have hB_empty : B = ∅ := by
      ext q; simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro hq; exact Bool.false_ne_true (hh₁.symm.trans hq.2.2.2.2.1)
    have hzero_t : ∀ a : Bool, negSensitivity (splitPair i H) (splitFiberPt i z a true) = 0 :=
      fun a ↦ by
        rw [negSensitivity_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq; rw [mem_negSensitiveCoords_iff_eq, hG_eval a true] at hq
        cases a <;> simp [hh₁] at hq
    have hle_f : ∀ a : Bool,
        negSensitivity (splitPair i H) (splitFiberPt i z a false) ≤ A.card + 1 := fun a ↦ by
      rw [negSensitivity_def]
      refine (Finset.card_le_card (t := insert (Sum.inr i) A) fun q hq ↦ ?_).trans
        (Finset.card_insert_le _ _)
      have hq1 : q ≠ Sum.inl i := fun h ↦ hG_not_inl a false (h ▸ hq)
      by_cases hq2 : q = Sum.inr i
      · exact Finset.mem_insert.mpr (Or.inl hq2)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        rw [mem_negSensitiveCoords_iff_eq] at hq
        have hzq : z q = false := by simpa [splitFiberPt, hq1, hq2] using hq.1
        have hfl := hq.2.2; rw [hG_other hq1 hq2 a false] at hfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₀, ?_⟩
        cases a <;> [exact hfl; exact (Bool.or_eq_false_iff.mp hfl).1]
    simp only [hzero_t, hB_empty, Finset.card_empty, Nat.cast_zero, Real.sqrt_zero, true_and,
      ↓reduceIte]
    have hs0 := Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_f false))
    have hs1 := Real.sqrt_le_sqrt (Nat.cast_le.mpr (hle_f true))
    linarith
  · have h_ff : negSensitivity (splitPair i H) (splitFiberPt i z false false) ≤ A.card := by
      rw [negSensitivity_def]; refine Finset.card_le_card fun q hq ↦ ?_
      have hq1 : q ≠ Sum.inl i := fun h ↦ hG_not_inl false false (h ▸ hq)
      have hq2 : q ≠ Sum.inr i := fun h ↦ by
        have hm := (hG_inr_iff false false).mp (h ▸ hq); simp [hh₁] at hm
      rw [mem_negSensitiveCoords_iff_eq] at hq
      have hzq : z q = false := by simpa [splitFiberPt, hq1, hq2] using hq.1
      have hfl := hq.2.2; rw [hG_other hq1 hq2 false false] at hfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₀, hfl⟩
    have h_tt : negSensitivity (splitPair i H) (splitFiberPt i z true true) ≤ B.card := by
      rw [negSensitivity_def]; refine Finset.card_le_card fun q hq ↦ ?_
      have hq1 : q ≠ Sum.inl i := fun h ↦ hG_not_inl true true (h ▸ hq)
      have hq2 : q ≠ Sum.inr i := fun h ↦ by
        have hm := (hG_inr_iff true true).mp (h ▸ hq); simp at hm
      rw [mem_negSensitiveCoords_iff_eq] at hq
      have hzq : z q = false := by simpa [splitFiberPt, hq1, hq2] using hq.1
      have hfl := hq.2.2; rw [hG_other hq1 hq2 true true] at hfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₁, hfl⟩
    have h_ft : negSensitivity (splitPair i H) (splitFiberPt i z false true) ≤ (A ∪ B).card := by
      rw [negSensitivity_def]; refine Finset.card_le_card fun q hq ↦ ?_
      have hq1 : q ≠ Sum.inl i := fun h ↦ hG_not_inl false true (h ▸ hq)
      have hq2 : q ≠ Sum.inr i := fun h ↦ by
        have hm := (hG_inr_iff false true).mp (h ▸ hq); simp at hm
      rw [mem_negSensitiveCoords_iff_eq] at hq
      have hzq : z q = false := by simpa [splitFiberPt, hq1, hq2] using hq.1
      have hfl := hq.2.2; rw [hG_other hq1 hq2 false true, Bool.and_eq_false_iff] at hfl
      rcases hfl with h0' | h1'
      · exact Finset.mem_union_left B
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₀, h0'⟩)
      · exact Finset.mem_union_right A
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₁, h1'⟩)
    have h_tf : negSensitivity (splitPair i H) (splitFiberPt i z true false) ≤ (A ∩ B).card := by
      rw [negSensitivity_def]; refine Finset.card_le_card fun q hq ↦ ?_
      have hq1 : q ≠ Sum.inl i := fun h ↦ hG_not_inl true false (h ▸ hq)
      have hq2 : q ≠ Sum.inr i := fun h ↦ by
        have hm := (hG_inr_iff true false).mp (h ▸ hq); simp [hh₁] at hm
      rw [mem_negSensitiveCoords_iff_eq] at hq
      have hzq : z q = false := by simpa [splitFiberPt, hq1, hq2] using hq.1
      have hfl := hq.2.2; rw [hG_other hq1 hq2 true false, Bool.or_eq_false_iff] at hfl
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₀, hfl.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hq2, hzq, hh₁, hfl.2⟩⟩
    simp only [Bool.true_eq_false, and_false, ↓reduceIte, add_zero]
    have hs_ff := Real.sqrt_le_sqrt (Nat.cast_le.mpr h_ff)
    have hs_tt := Real.sqrt_le_sqrt (Nat.cast_le.mpr h_tt)
    have hs_ft := Real.sqrt_le_sqrt (Nat.cast_le.mpr h_ft)
    have hs_tf := Real.sqrt_le_sqrt (Nat.cast_le.mpr h_tf)
    have hsub := sqrt_union_add_sqrt_inter_le A B
    linarith

private lemma bool_and_le_and {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ && b₁) ≤ (a₂ && b₂) := by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

private lemma bool_or_le_or {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ || b₁) ≤ (a₂ || b₂) := by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

private def splitList {ι : Type*} [DecidableEq ι] (L : List ι) (f : Ω[ι] → Bool) :
    Ω[ι ⊕ ι] → Bool :=
  L.foldl (fun H i ↦ splitPair i H) (fun z ↦ f (fun k ↦ z (Sum.inl k)))

private lemma splitList_props {ι : Type*} [Fintype ι] [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) (f : Ω[ι] → Bool) :
    (∀ k ∉ L, ∀ (z : Ω[ι ⊕ ι]) (b : Bool),
      splitList L f (Function.update z (Sum.inr k) b) = splitList L f z) ∧
    (∀ i ∈ L, ∀ z : Ω[ι ⊕ ι],
      splitList L f (Function.update z (Sum.inl i) false) ≤
        splitList L f (Function.update z (Sum.inl i) true) ∧
      splitList L f (Function.update z (Sum.inr i) true) ≤
        splitList L f (Function.update z (Sum.inr i) false)) ∧
    (∀ x y : Ω[ι], splitList L f (Sum.elim x y) =
      switchList (L.filter (fun k ↦ bne (x k) (y k))) f x) ∧
    cubeExpect (fun z ↦ Real.sqrt (negSensitivity (splitList L f) z : ℝ)) ≤
      cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun k _ z b ↦ rfl, fun i hi ↦ False.elim (List.not_mem_nil hi),
      fun x y ↦ rfl, ?_⟩
    rw [cubeExpect_sum_elim]
    refine (cubeExpect_mono fun x ↦ ?_).trans_eq rfl
    have hpt : ∀ y : Ω[ι],
        negSensitivity (splitList ([] : List ι) f) (Sum.elim x y) = negSensitivity f x :=
      fun y ↦ by
        rw [negSensitivity_def, negSensitivity_def]
        have hmap : (negSensitiveCoords f x).map ⟨Sum.inl, Sum.inl_injective⟩ =
            negSensitiveCoords (fun z : Ω[ι ⊕ ι] ↦ f (fun k ↦ z (Sum.inl k))) (Sum.elim x y) := by
          ext q
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_negSensitiveCoords_iff_eq]
          rcases q with k | k
          · simp only [Sum.inl.injEq, exists_eq_right, Sum.elim_inl]
            have hfl : (fun j ↦ flipCoord (Sum.inl k) (Sum.elim x y) (Sum.inl j)) =
                flipCoord k x := by
              ext j; by_cases hj : j = k
              · subst hj; simp
              · rw [flipCoord_of_ne _ (Sum.inl_injective.ne hj), Sum.elim_inl, flipCoord_of_ne x hj]
            rw [hfl]
          · have h0 : (fun j ↦ Sum.elim x y (Sum.inl j)) = x := rfl
            have hfl : (fun j ↦ flipCoord (Sum.inr k) (Sum.elim x y) (Sum.inl j)) = x := by
              ext j; simp [flipCoord_of_ne _ Sum.inl_ne_inr]
            rw [h0, hfl]; cases f x <;> simp
        dsimp [splitList]; rw [← hmap, Finset.card_map]
    simp_rw [hpt, cubeExpect_const]; exact le_rfl
  | append_singleton L i ih =>
    rw [List.nodup_append] at hnd
    have hndL : L.Nodup := hnd.1
    have hi_notMem : i ∉ L := fun hm ↦ hnd.2.2 i hm i (List.mem_singleton.mpr rfl) rfl
    obtain ⟨hind, hmono, heval, hsens⟩ := ih hndL
    have hstep_eq : splitList (L ++ [i]) f = splitPair i (splitList L f) := by simp [splitList]
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk z b
      have hki : k ≠ i := fun heq ↦ hk (by simp [heq])
      have hkL : k ∉ L := fun hm ↦ hk (List.mem_append_left [i] hm)
      dsimp [splitPair]
      rw [splitFiberPt_update_other i Sum.inr_ne_inl (Sum.inr_injective.ne hki),
        splitFiberPt_update_other i Sum.inr_ne_inl (Sum.inr_injective.ne hki),
        hind k hkL, hind k hkL]
      have h1 : Function.update z (Sum.inr k) b (Sum.inl i) = z (Sum.inl i) := by simp
      have h2 : Function.update z (Sum.inr k) b (Sum.inr i) = z (Sum.inr i) := by simp [hki.symm]
      rw [h1, h2]
    · intro j hj z
      rcases List.mem_append.mp hj with hjL | hji
      · have hji_ne : j ≠ i := fun heq ↦ hi_notMem (heq ▸ hjL)
        refine ⟨?_, ?_⟩
        · dsimp [splitPair]
          simp only [splitFiberPt_update_other i (Sum.inl_injective.ne hji_ne) Sum.inl_ne_inr,
            Function.update_of_ne (Sum.inl_injective.ne hji_ne.symm),
            Function.update_of_ne Sum.inr_ne_inl]
          have h0 := (hmono j hjL (splitFiberPt i z false false)).1
          have h1 := (hmono j hjL (splitFiberPt i z true false)).1
          cases z (Sum.inl i) <;> cases z (Sum.inr i)
          · exact h0
          · exact bool_and_le_and h0 h1
          · exact bool_or_le_or h0 h1
          · exact h1
        · dsimp [splitPair]
          simp only [splitFiberPt_update_other i Sum.inr_ne_inl (Sum.inr_injective.ne hji_ne),
            Function.update_of_ne Sum.inl_ne_inr,
            Function.update_of_ne (Sum.inr_injective.ne hji_ne.symm)]
          have h0 := (hmono j hjL (splitFiberPt i z false false)).2
          have h1 := (hmono j hjL (splitFiberPt i z true false)).2
          cases z (Sum.inl i) <;> cases z (Sum.inr i)
          · exact h0
          · exact bool_and_le_and h0 h1
          · exact bool_or_le_or h0 h1
          · exact h1
      · rw [List.mem_singleton] at hji; subst hji
        refine ⟨?_, ?_⟩
        · dsimp [splitPair]
          have hu : ∀ a c : Bool,
              splitFiberPt j (Function.update z (Sum.inl j) a) c false =
                splitFiberPt j z c false := fun a c ↦ by
            ext q; rcases q with r | r <;> by_cases hr : r = j
            · subst hr; simp [splitFiberPt]
            · simp [splitFiberPt, hr]
            · subst hr; simp [splitFiberPt]
            · simp [splitFiberPt, hr]
          simp only [hu, Function.update_self, Function.update_of_ne Sum.inr_ne_inl]
          cases z (Sum.inr j) <;>
            cases splitList L f (splitFiberPt j z false false) <;>
            cases splitList L f (splitFiberPt j z true false) <;> decide
        · dsimp [splitPair]
          have hu : ∀ b c : Bool,
              splitFiberPt j (Function.update z (Sum.inr j) b) c false =
                splitFiberPt j z c false := fun b c ↦ by
            ext q; rcases q with r | r <;> by_cases hr : r = j
            · subst hr; simp [splitFiberPt]
            · simp [splitFiberPt, hr]
            · subst hr; simp [splitFiberPt]
            · simp [splitFiberPt, hr]
          simp only [hu, Function.update_self, Function.update_of_ne Sum.inl_ne_inr]
          cases z (Sum.inl j) <;>
            cases splitList L f (splitFiberPt j z false false) <;>
            cases splitList L f (splitFiberPt j z true false) <;> decide
    · intro x y
      have hfib : ∀ a : Bool,
          splitFiberPt i (Sum.elim x y) a false =
            Sum.elim (Function.update x i a) (Function.update y i false) := fun a ↦ by
        ext q; dsimp [splitFiberPt]; rcases q with r | r <;> by_cases hr : r = i
        · subst hr; rw [Function.update_self, Sum.elim_inl, Function.update_self]
        · rw [Function.update_of_ne (Sum.inl_injective.ne hr),
            Function.update_of_ne Sum.inl_ne_inr, Sum.elim_inl, Sum.elim_inl,
            Function.update_of_ne hr]
        · subst hr; rw [Function.update_of_ne Sum.inr_ne_inl, Function.update_self,
            Sum.elim_inr, Function.update_self]
        · rw [Function.update_of_ne Sum.inr_ne_inl,
            Function.update_of_ne (Sum.inr_injective.ne hr), Sum.elim_inr, Sum.elim_inr,
            Function.update_of_ne hr]
      have hflt : ∀ a : Bool,
          L.filter (fun k ↦ bne (Function.update x i a k) (Function.update y i false k)) =
            L.filter (fun k ↦ bne (x k) (y k)) := fun a ↦
        List.filter_congr fun k hk ↦ by
          have hki : k ≠ i := fun heq ↦ hi_notMem (heq ▸ hk)
          simp [hki]
      dsimp [splitPair]
      rw [hfib false, hfib true, heval, heval, hflt false, hflt true, List.filter_append,
        List.filter_singleton]
      cases hxi : x i <;> cases hyi : y i
      · have hux : Function.update x i false = x := by rw [← hxi, Function.update_eq_self]
        simp [hux]
      · simp [hxi, switchList_append, coordSwitch_apply]
      · simp [hxi, switchList_append, coordSwitch_apply]
      · have hux : Function.update x i true = x := by rw [← hxi, Function.update_eq_self]
        simp [hux]
    · exact (cubeExpect_sqrt_negSensitivity_splitPair_le i (hind i hi_notMem)).trans hsens

private lemma boolDist_antipodal_le_four_mul_boolVar {ι : Type*} [Fintype ι] (g : Ω[ι] → Bool) :
    boolDist g (fun y ↦ g (antipodal y)) ≤ 4 * boolVar g := by
  let p : ℝ := boolProb g
  have hp_anti : cubeExpect (fun y : Ω[ι] ↦ (g (antipodal y)).toReal) = p := by
    dsimp [p]; rw [boolProb_def, cubeExpect_antipodal (fun y ↦ (g y).toReal)]
  have hle_p : boolDist g (fun y ↦ g (antipodal y)) ≤ 2 * p := by
    rw [boolDist_eq_cubeExpect_ne]
    refine (cubeExpect_mono (g := fun y ↦ (g y).toReal + (g (antipodal y)).toReal)
      fun y ↦ by cases g y <;> cases g (antipodal y) <;> norm_num).trans_eq ?_
    rw [cubeExpect_add, ← boolProb_def, hp_anti]; ring
  have hle_1mp : boolDist g (fun y ↦ g (antipodal y)) ≤ 2 * (1 - p) := by
    rw [boolDist_eq_cubeExpect_ne]
    refine (cubeExpect_mono (g := fun y ↦ (1 - (g y).toReal) + (1 - (g (antipodal y)).toReal))
      fun y ↦ by cases g y <;> cases g (antipodal y) <;> norm_num).trans_eq ?_
    rw [cubeExpect_add, cubeExpect_sub, cubeExpect_sub, cubeExpect_const, ← boolProb_def,
      hp_anti]; ring
  rw [boolVar_eq_boolProb_mul_one_sub]
  change boolDist g (fun y ↦ g (antipodal y)) ≤ 4 * (p * (1 - p))
  rcases le_total p (1 / 2) with hp | hp <;> nlinarith [boolProb_nonneg g, boolProb_le_one g]

private def xorEquiv {ι : Type*} (x : Ω[ι]) : Ω[ι] ≃ Ω[ι] where
  toFun y i := bne (x i) (y i)
  invFun s i := bne (x i) (s i)
  left_inv y := funext fun i ↦ by dsimp; cases x i <;> cases y i <;> rfl
  right_inv s := funext fun i ↦ by dsimp; cases x i <;> cases s i <;> rfl

/-- **Khot–Minzer–Safra Antipodal Switch-List Disagreement Inequality**: for every finite index type
$\iota$, every duplicate-free ordering $L : \mathrm{List}\,\iota$ covering $\iota$, and every
Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$,
$\mathbb{E}_s\bigl[\mathrm{dist}(S_{L|_s} f, S_{L|_{\bar{s}}} f)\bigr] \le
32\,\mathbb{E}_x\bigl[\sqrt{\mathrm{sens}^-_f(x)}\bigr]$. -/
theorem boolDist_switchList_antipodal_le {ι : Type*} [Fintype ι] {L : List ι}
    (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L) (f : (ι → Bool) → Bool) :
    cubeExpect (fun s : ι → Bool ↦
      boolDist (switchList (L.filter (fun i ↦ s i)) f)
        (switchList (L.filter (fun i ↦ antipodal s i)) f)) ≤
      32 * cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  classical
  obtain ⟨-, hmono, heval, hsens⟩ := splitList_props hnd f
  let G : Ω[ι ⊕ ι] → Bool := splitList L f
  have hneg_eq_oneSided : ∀ x y : Ω[ι],
      negSensitivity G (Sum.elim x y) =
        oneSidedSensitivity (fun y' ↦ G (Sum.elim x y')) y := fun x y ↦ by
    rw [negSensitivity_def, oneSidedSensitivity_def]
    have hmap : (oneSidedSensitiveCoords (fun y' ↦ G (Sum.elim x y')) y).map
        ⟨Sum.inr, Sum.inr_injective⟩ = negSensitiveCoords G (Sum.elim x y) := by
      ext q
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_oneSidedSensitiveCoords_iff,
        mem_negSensitiveCoords_iff_eq]
      rcases q with i | i
      · simp only [reduceCtorEq, and_false, exists_false, false_iff]
        rintro ⟨hxi, hGt, hGf⟩
        have h1 : Function.update (Sum.elim x y) (Sum.inl i) false = Sum.elim x y := by
          ext r; rcases r with k | k
          · by_cases hk : k = i
            · subst hk; exact (Function.update_self ..).trans hxi.symm
            · simp [hk]
          · simp
        have h2 : Function.update (Sum.elim x y) (Sum.inl i) true =
            flipCoord (Sum.inl i) (Sum.elim x y) := by
          ext r; rcases r with k | k
          · by_cases hk : k = i
            · subst hk; simpa using hxi
            · simp [hk, flipCoord_of_ne _ (Sum.inl_injective.ne hk)]
          · simp [flipCoord_of_ne _ Sum.inr_ne_inl]
        have hle := (hmono i (hmem i) (Sum.elim x y)).1
        dsimp [G] at hGt hGf; rw [h1, h2, hGt, hGf] at hle
        exact (by decide : ¬ (true ≤ false)) hle
      · simp only [Sum.inr.injEq, exists_eq_right, Sum.elim_inr]
        have hfl_inr : flipCoord (Sum.inr i) (Sum.elim x y) = Sum.elim x (flipCoord i y) := by
          ext r; rcases r with k | k
          · simp [flipCoord_of_ne _ Sum.inl_ne_inr]
          · by_cases hk : k = i
            · subst hk; simp
            · simp [flipCoord_of_ne _ (Sum.inr_injective.ne hk), flipCoord_of_ne y hk]
        rw [hfl_inr]
        refine ⟨fun ⟨hGt, hGf⟩ ↦ ⟨?_, hGt, hGf⟩, fun ⟨_, hGt, hGf⟩ ↦ ⟨hGt, hGf⟩⟩
        by_contra hyi
        have hyi_t : y i = true := Bool.eq_true_of_ne_false hyi
        have h1 : Function.update (Sum.elim x y) (Sum.inr i) true = Sum.elim x y := by
          ext r; rcases r with k | k
          · simp
          · by_cases hk : k = i <;> [subst hk; skip] <;> [simp [hyi_t]; simp [hk]]
        have h2 : Function.update (Sum.elim x y) (Sum.inr i) false =
            Sum.elim x (flipCoord i y) := by
          ext r; rcases r with k | k
          · simp
          · by_cases hk : k = i <;> [subst hk; skip] <;>
              [simp [hyi_t]; simp [hk, flipCoord_of_ne _ hk]]
        have hle := (hmono i (hmem i) (Sum.elim x y)).2
        dsimp [G] at hGt hGf
        rw [h1, h2, hGt, hGf] at hle
        exact (by decide : ¬ (true ≤ false)) hle
    rw [← hmap, Finset.card_map]
  have hlhs_eq :
      cubeExpect (fun s : Ω[ι] ↦
        boolDist (switchList (L.filter (fun i ↦ s i)) f)
          (switchList (L.filter (fun i ↦ antipodal s i)) f)) =
      cubeExpect (fun x : Ω[ι] ↦
        boolDist (fun y ↦ G (Sum.elim x y)) (fun y ↦ G (Sum.elim x (antipodal y)))) := by
    simp_rw [boolDist_eq_cubeExpect_ne]
    have hswap_sx :
        cubeExpect (fun s : Ω[ι] ↦
          cubeExpect (fun x : Ω[ι] ↦
            if switchList (L.filter (fun i ↦ s i)) f x ≠
              switchList (L.filter (fun i ↦ antipodal s i)) f x then (1 : ℝ) else 0)) =
        cubeExpect (fun x : Ω[ι] ↦
          cubeExpect (fun s : Ω[ι] ↦
            if switchList (L.filter (fun i ↦ s i)) f x ≠
              switchList (L.filter (fun i ↦ antipodal s i)) f x then (1 : ℝ) else 0)) := by
      simp_rw [cubeExpect_def, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hswap_sx]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    rw [← cubeExpect_comp_equiv (xorEquiv x)]
    refine congr_arg cubeExpect (funext fun y ↦ ?_)
    have he1 : switchList (L.filter (fun i ↦ xorEquiv x y i)) f x = G (Sum.elim x y) :=
      (heval x y).symm
    have he2 : switchList (L.filter (fun i ↦ antipodal (xorEquiv x y) i)) f x =
        G (Sum.elim x (antipodal y)) := by
      have hanti_xor : (fun i ↦ antipodal (xorEquiv x y) i) =
          fun i ↦ bne (x i) (antipodal y i) :=
        funext fun i ↦ by dsimp [xorEquiv]; cases x i <;> cases y i <;> rfl
      rw [hanti_xor]; exact (heval x (antipodal y)).symm
    rw [he1, he2]
  rw [hlhs_eq]
  calc cubeExpect (fun x : Ω[ι] ↦
        boolDist (fun y ↦ G (Sum.elim x y)) (fun y ↦ G (Sum.elim x (antipodal y))))
      ≤ cubeExpect (fun x : Ω[ι] ↦ 4 * boolVar (fun y ↦ G (Sum.elim x y))) :=
        cubeExpect_mono fun x ↦ boolDist_antipodal_le_four_mul_boolVar _
    _ = 32 * cubeExpect (fun x : Ω[ι] ↦
          (1 / 8 : ℝ) * boolVar (fun y ↦ G (Sum.elim x y))) := by
        rw [cubeExpect_smul, cubeExpect_smul]; ring
    _ ≤ 32 * cubeExpect (fun x : Ω[ι] ↦
          cubeExpect (fun y : Ω[ι] ↦
            Real.sqrt (oneSidedSensitivity (fun y' ↦ G (Sum.elim x y')) y : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (cubeExpect_mono fun x ↦
            one_eighth_boolVar_le_cubeExpect_sqrt_oneSidedSensitivity _) (by norm_num)
    _ = 32 * cubeExpect (fun z : Ω[ι ⊕ ι] ↦ Real.sqrt (negSensitivity G z : ℝ)) := by
        rw [cubeExpect_sum_elim]; simp_rw [hneg_eq_oneSided]
    _ ≤ 32 * cubeExpect (fun x : Ω[ι] ↦ Real.sqrt (negSensitivity f x : ℝ)) :=
        mul_le_mul_of_nonneg_left hsens (by norm_num)

end SplitOperator

/-! ### Average Switch Distance and Strong Dimension Induction -/

section StrongInduction

private def avgSwitchDist {n : ℕ} (f : Ω[Fin n] → Bool) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), boolDist f (switchList ((List.finRange n).map π) f)) /
    (Nat.factorial n : ℝ)

private lemma avgSwitchDist_nonneg {n : ℕ} (f : Ω[Fin n] → Bool) : 0 ≤ avgSwitchDist f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ boolDist_nonneg _ _) (Nat.cast_nonneg _)

private lemma card_perm_fin (n : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin]

private lemma monoDist_le_avgSwitchDist {n : ℕ} (f : Ω[Fin n] → Bool) :
    monoDist f ≤ avgSwitchDist f := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hterm : ∀ π : Equiv.Perm (Fin n),
      monoDist f ≤ boolDist f (switchList ((List.finRange n).map π) f) := fun π ↦ by
    refine monoDist_le_of_monotone (monotone_iff_forall_negCoordInf_eq_zero.mpr fun i ↦ ?_)
    refine negCoordInf_switchList_eq_zero_of_mem ?_ f
    exact List.mem_map.mpr ⟨π.symm i, List.mem_finRange _, π.apply_symm_apply i⟩
  rw [avgSwitchDist, le_div_iff₀ hfac_pos]
  calc monoDist f * (Nat.factorial n : ℝ)
      = ∑ _ : Equiv.Perm (Fin n), monoDist f := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin, mul_comm]
    _ ≤ ∑ π : Equiv.Perm (Fin n), boolDist f (switchList ((List.finRange n).map π) f) :=
        Finset.sum_le_sum fun π _ ↦ hterm π

private lemma boolDist_switchList_le_sum_negCoordInf {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    (f : Ω[Fin n] → Bool) :
    boolDist f (switchList L f) ≤ ∑ i ∈ L.toFinset, negCoordInf i f := by
  induction L using List.reverseRecOn with
  | nil => simp [boolDist_self]
  | append_singleton L i ih =>
    rw [List.nodup_append] at hnd
    have hi_not : i ∉ L.toFinset := by
      rw [List.mem_toFinset]
      exact fun hm ↦ hnd.2.2 i hm i (List.mem_singleton.mpr rfl) rfl
    have hset : (L ++ [i]).toFinset = insert i L.toFinset := by ext x; simp
    rw [switchList_append, switchList_cons, switchList_nil, hset, Finset.sum_insert hi_not]
    calc boolDist f (coordSwitch i (switchList L f))
        ≤ boolDist f (switchList L f) +
            boolDist (switchList L f) (coordSwitch i (switchList L f)) :=
          boolDist_triangle _ _ _
      _ = boolDist f (switchList L f) + negCoordInf i (switchList L f) := by
          rw [boolDist_coordSwitch_eq]
      _ ≤ (∑ j ∈ L.toFinset, negCoordInf j f) + negCoordInf i f :=
          add_le_add (ih hnd.1) (negCoordInf_switchList_le L i f)
      _ = negCoordInf i f + ∑ j ∈ L.toFinset, negCoordInf j f := add_comm _ _

private lemma avgSwitchDist_le_of_le_four {n : ℕ} (hn : n ≤ 4) (f : Ω[Fin n] → Bool) :
    avgSwitchDist f ≤ 320 * cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let T : ℝ := cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))
  have hT_nn : 0 ≤ T := cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
  have htot_le : negTotalInf f ≤ 4 * T := by
    rw [negTotalInf_eq_two_mul_cubeExpect_negSensitivity]
    have hpt : ∀ x : Ω[Fin n], (negSensitivity f x : ℝ) ≤ 2 * Real.sqrt (negSensitivity f x : ℝ) :=
      fun x ↦ by
        have hle4 : (negSensitivity f x : ℝ) ≤ 4 := by
          have h1 := negSensitivity_le_card f x
          rw [Fintype.card_fin] at h1
          exact_mod_cast h1.trans hn
        have hsqrt_le2 : Real.sqrt (negSensitivity f x : ℝ) ≤ 2 :=
          (Real.sqrt_le_sqrt hle4).trans_eq
            (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
        calc (negSensitivity f x : ℝ)
            = Real.sqrt (negSensitivity f x : ℝ) * Real.sqrt (negSensitivity f x : ℝ) :=
              (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
          _ ≤ 2 * Real.sqrt (negSensitivity f x : ℝ) :=
              mul_le_mul_of_nonneg_right hsqrt_le2 (Real.sqrt_nonneg _)
    calc 2 * cubeExpect (fun x ↦ (negSensitivity f x : ℝ))
        ≤ 2 * cubeExpect (fun x ↦ 2 * Real.sqrt (negSensitivity f x : ℝ)) :=
          mul_le_mul_of_nonneg_left (cubeExpect_mono hpt) zero_le_two
      _ = 4 * T := by rw [cubeExpect_smul]; ring
  have hterm : ∀ π : Equiv.Perm (Fin n),
      boolDist f (switchList ((List.finRange n).map π) f) ≤ 320 * T := fun π ↦ by
    have hnd : ((List.finRange n).map π).Nodup := (List.nodup_finRange n).map π.injective
    have h1 := boolDist_switchList_le_sum_negCoordInf hnd f
    have h2 : (∑ i ∈ ((List.finRange n).map π).toFinset, negCoordInf i f) ≤ negTotalInf f := by
      rw [negTotalInf_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ negCoordInf_nonneg i f
    linarith [h1.trans h2]
  rw [avgSwitchDist, div_le_iff₀ hfac_pos]
  calc (∑ π : Equiv.Perm (Fin n), boolDist f (switchList ((List.finRange n).map π) f))
      ≤ ∑ _ : Equiv.Perm (Fin n), 320 * T := Finset.sum_le_sum fun π _ ↦ hterm π
    _ = 320 * T * (Nat.factorial n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin, mul_comm]

private def permOfFullList {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup)
    (hmem : ∀ r : Fin m, r ∈ L) : Equiv.Perm (Fin m) :=
  let hperm : L.Perm (List.finRange m) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr
      fun r ↦ ⟨fun _ ↦ List.mem_finRange r, fun _ ↦ hmem r⟩
  let hlen : L.length = m := hperm.length_eq.trans List.length_finRange
  have hinj : Function.Injective (fun r : Fin m ↦ L[r.val]'(by omega)) := fun r₁ r₂ heq ↦
    Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd)
      (a₁ := ⟨r₁.val, by omega⟩) (a₂ := ⟨r₂.val, by omega⟩) heq))
  Equiv.ofBijective (fun r : Fin m ↦ L[r.val]'(by omega))
    (Finite.injective_iff_bijective.mp hinj)

private lemma map_permOfFullList {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup)
    (hmem : ∀ r : Fin m, r ∈ L) :
    (List.finRange m).map (permOfFullList L hnd hmem) = L := by
  have hperm : L.Perm (List.finRange m) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr
      fun r ↦ ⟨fun _ ↦ List.mem_finRange r, fun _ ↦ hmem r⟩
  have hlen : L.length = m := hperm.length_eq.trans List.length_finRange
  exact List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [permOfFullList]

private lemma coordSwitch_subcubeMerge {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (u : Ω[↥(Jᶜ)]) (r : Fin k) (g : Ω[Fin n] → Bool) (z : Ω[Fin k]) :
    coordSwitch (eJ r).val g (subcubeMerge J (cubeCongr eJ z) u) =
      coordSwitch r (fun z' ↦ g (subcubeMerge J (cubeCongr eJ z') u)) z := by
  have hupd : ∀ b : Bool,
      Function.update (subcubeMerge J (cubeCongr eJ z) u) (eJ r).val b =
        subcubeMerge J (cubeCongr eJ (Function.update z r b)) u := fun b ↦ by
    ext i
    by_cases hi : i ∈ J
    · by_cases hir : i = (eJ r).val
      · subst hir
        have hsub : (⟨(eJ r).val, hi⟩ : ↥J) = eJ r := Subtype.ext rfl
        simp [subcubeMerge_def, hi, hsub]
      · have hsub : eJ.symm ⟨i, hi⟩ ≠ r := fun h ↦
          hir (by simpa using congr_arg (fun q : ↥J ↦ q.val) (eJ.symm_apply_eq.mp h))
        simp [subcubeMerge_def, hi, hir, hsub]
    · have hir : i ≠ (eJ r).val := fun h ↦ hi (h ▸ (eJ r).property)
      simp [subcubeMerge_def, hi, hir]
  have hzr : subcubeMerge J (cubeCongr eJ z) u (eJ r).val = z r := by
    have hi : (eJ r).val ∈ J := (eJ r).property
    have hsub : (⟨(eJ r).val, hi⟩ : ↥J) = eJ r := Subtype.ext rfl
    simp [subcubeMerge_def, hi, hsub]
  rw [coordSwitch_apply, coordSwitch_apply, hzr, hupd false, hupd true]

private lemma switchList_subcubeMerge {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (u : Ω[↥(Jᶜ)]) (M : List (Fin k)) (f : Ω[Fin n] → Bool) (z : Ω[Fin k]) :
    switchList (M.map (fun r ↦ (eJ r).val)) f (subcubeMerge J (cubeCongr eJ z) u) =
      switchList M (fun z' ↦ f (subcubeMerge J (cubeCongr eJ z') u)) z := by
  induction M generalizing f with
  | nil => rfl
  | cons r M ih =>
    have heq_fn : (fun z' ↦ coordSwitch (eJ r).val f (subcubeMerge J (cubeCongr eJ z') u)) =
        coordSwitch r (fun z' ↦ f (subcubeMerge J (cubeCongr eJ z') u)) :=
      funext (coordSwitch_subcubeMerge J eJ u r f)
    rw [List.map_cons, switchList_cons, switchList_cons, ih (coordSwitch (eJ r).val f), heq_fn]

private lemma boolDist_switchList_subcubeMerge {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (M : List (Fin k)) (f : Ω[Fin n] → Bool) :
    boolDist f (switchList (M.map (fun r ↦ (eJ r).val)) f) =
      cubeExpect (fun u : Ω[↥(Jᶜ)] ↦
        boolDist (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u))
          (switchList M (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u)))) := by
  rw [boolDist_eq_cubeExpect_ne, cubeExpect_subcubeMerge J]
  refine congr_arg cubeExpect (funext fun u ↦ ?_)
  rw [← cubeExpect_comp_cubeCongr eJ, boolDist_eq_cubeExpect_ne]
  refine congr_arg cubeExpect (funext fun z ↦ ?_)
  rw [switchList_subcubeMerge J eJ u M f z]

private lemma negSensitivity_subcubeMerge_cubeCongr {n k : ℕ} (J : Finset (Fin n))
    (eJ : Fin k ≃ ↥J) (u : Ω[↥(Jᶜ)]) (f : Ω[Fin n] → Bool) (z : Ω[Fin k]) :
    negSensitivity (fun z' ↦ f (subcubeMerge J (cubeCongr eJ z') u)) z =
      (negSensitiveCoords f (subcubeMerge J (cubeCongr eJ z) u) ∩ J).card := by
  rw [negSensitivity_comp_cubeCongr eJ (fun w ↦ f (subcubeMerge J w u)) z, negSensitivity_def]
  have hmap : (negSensitiveCoords (fun w ↦ f (subcubeMerge J w u)) (cubeCongr eJ z)).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      negSensitiveCoords f (subcubeMerge J (cubeCongr eJ z) u) ∩ J := by
    ext i
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_inter,
      mem_negSensitiveCoords_iff_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      rw [subcubeMerge_flipCoord_left] at hj
      have hjv : subcubeMerge J (cubeCongr eJ z) u j.val = cubeCongr eJ z j := by
        simp [subcubeMerge_def, j.property]
      rw [hjv]; exact ⟨hj, j.property⟩
    · rintro ⟨⟨hi0, hft, hff⟩, hiJ⟩
      refine ⟨⟨i, hiJ⟩, ?_, rfl⟩
      rw [subcubeMerge_flipCoord_left]
      have hjv : cubeCongr eJ z ⟨i, hiJ⟩ = subcubeMerge J (cubeCongr eJ z) u i := by
        simp [subcubeMerge_def, hiJ]
      exact ⟨hjv.trans hi0, hft, hff⟩
  rw [← hmap, Finset.card_map]

private def liftSubPerm {n k : ℕ} (J : Finset (Fin n)) (eJ : Fin k ≃ ↥J)
    (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) where
  toFun i := if hi : i ∈ J then (eJ (τ (eJ.symm ⟨i, hi⟩))).val else i
  invFun i := if hi : i ∈ J then (eJ (τ.symm (eJ.symm ⟨i, hi⟩))).val else i
  left_inv i := by
    by_cases hi : i ∈ J
    · have hi' : (eJ (τ (eJ.symm ⟨i, hi⟩))).val ∈ J := (eJ _).property
      simp [hi, hi']
    · simp [hi]
  right_inv i := by
    by_cases hi : i ∈ J
    · have hi' : (eJ (τ.symm (eJ.symm ⟨i, hi⟩))).val ∈ J := (eJ _).property
      simp [hi, hi']
    · simp [hi]

private lemma avgSwitchDist_filter_eq {n : ℕ} (f : Ω[Fin n] → Bool) (s : Ω[Fin n]) :
    (∑ π : Equiv.Perm (Fin n),
      boolDist f (switchList (((List.finRange n).map π).filter (fun i ↦ s i)) f)) /
        (Nat.factorial n : ℝ) =
      cubeExpect (fun u : Ω[↥((boolSupport s)ᶜ)] ↦
        avgSwitchDist (fun z : Ω[Fin (Fintype.card ↥(boolSupport s))] ↦
          f (subcubeMerge (boolSupport s)
            (cubeCongr (Fintype.equivFin ↥(boolSupport s)).symm z) u))) := by
  let J : Finset (Fin n) := boolSupport s
  let k : ℕ := Fintype.card ↥J
  let eJ : Fin k ≃ ↥J := (Fintype.equivFin ↥J).symm
  let pull : Equiv.Perm (Fin n) → List (Fin k) := fun π ↦
    ((List.finRange n).map π).filterMap
      (fun i ↦ if hi : i ∈ J then some (eJ.symm ⟨i, hi⟩) else none)
  have hpull_map : ∀ π : Equiv.Perm (Fin n),
      (pull π).map (fun r ↦ (eJ r).val) = ((List.finRange n).map π).filter (fun i ↦ s i) :=
    fun π ↦ by
      dsimp [pull]
      induction ((List.finRange n).map π) with
      | nil => rfl
      | cons i tl ih =>
        have hiJ : i ∈ J ↔ s i = true := mem_boolSupport_iff
        by_cases hi : i ∈ J
        · have hsi : s i = true := hiJ.mp hi; simp [hi, hsi, ih]
        · have hsi : s i = false := Bool.eq_false_iff.mpr (mt hiJ.mpr hi); simp [hi, hsi, ih]
  have hpull_nd : ∀ π : Equiv.Perm (Fin n), (pull π).Nodup := fun π ↦ by
    dsimp [pull]
    refine ((List.nodup_finRange n).map π.injective).filterMap fun i₁ i₂ b h1 h2 ↦ ?_
    rw [Option.mem_def] at h1 h2
    split_ifs at h1 with hi1; split_ifs at h2 with hi2
    exact congr_arg Subtype.val (eJ.symm.injective (Option.some.inj (h1.trans h2.symm)))
  have hpull_mem : ∀ (π : Equiv.Perm (Fin n)) (r : Fin k), r ∈ pull π := fun π r ↦ by
    dsimp [pull]; rw [List.mem_filterMap]
    exact ⟨(eJ r).val, List.mem_map.mpr ⟨π.symm (eJ r).val, List.mem_finRange _,
      π.apply_symm_apply _⟩, by simp [(eJ r).property]⟩
  have hpull_lift : ∀ (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k)),
      pull (π.trans (liftSubPerm J eJ τ)) = (pull π).map τ := fun π τ ↦ by
    dsimp [pull]; rw [← List.map_map]
    induction List.map (⇑π) (List.finRange n) with
    | nil => rfl
    | cons i tl ih =>
      by_cases hi : i ∈ J
      · have hli : liftSubPerm J eJ τ i ∈ J := by dsimp [liftSubPerm]; simp [hi, (eJ _).property]
        have hval : (⟨liftSubPerm J eJ τ i, hli⟩ : ↥J) = eJ (τ (eJ.symm ⟨i, hi⟩)) := by
          ext; dsimp [liftSubPerm]; simp [hi]
        simp [hi, hli, hval, ih]
      · have hli : liftSubPerm J eJ τ i ∉ J := by dsimp [liftSubPerm]; simp [hi]
        simp [hi, hli, ih]
  let γ : Equiv.Perm (Fin n) → Equiv.Perm (Fin k) := fun π ↦
    permOfFullList (pull π) (hpull_nd π) (hpull_mem π)
  have hpull_eq_γ : ∀ π : Equiv.Perm (Fin n), pull π = (List.finRange k).map (γ π) :=
    fun π ↦ (map_permOfFullList _ _ _).symm
  have hfac_n : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_k : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexch :
      (∑ π : Equiv.Perm (Fin n),
        cubeExpect (fun u : Ω[↥(Jᶜ)] ↦
          boolDist (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u))
            (switchList (pull π) (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u))))) /
          (Nat.factorial n : ℝ) =
      cubeExpect (fun u : Ω[↥(Jᶜ)] ↦
        (∑ π : Equiv.Perm (Fin n),
          boolDist (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u))
            (switchList (pull π) (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u)))) /
          (Nat.factorial n : ℝ)) := by
    rw [← cubeExpect_sum]
    simp_rw [div_eq_inv_mul]
    rw [cubeExpect_smul]
  suffices hinner : ∀ u : Ω[↥(Jᶜ)],
      (∑ π : Equiv.Perm (Fin n),
        boolDist (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u))
          (switchList (pull π) (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u)))) /
        (Nat.factorial n : ℝ) =
      avgSwitchDist (fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u)) by
    simp_rw [← hpull_map, boolDist_switchList_subcubeMerge J eJ]
    rw [hexch]
    exact congr_arg cubeExpect (funext hinner)
  intro u
  let fu : Ω[Fin k] → Bool := fun z ↦ f (subcubeMerge J (cubeCongr eJ z) u)
  change (∑ π : Equiv.Perm (Fin n), boolDist fu (switchList (pull π) fu)) /
    (Nat.factorial n : ℝ) = avgSwitchDist fu
  have hinv_τ : ∀ τ : Equiv.Perm (Fin k),
      (∑ π : Equiv.Perm (Fin n), boolDist fu (switchList (pull π) fu)) =
        ∑ π : Equiv.Perm (Fin n), boolDist fu (switchList ((pull π).map τ) fu) := fun τ ↦ by
    let eqv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun π ↦ π.trans (liftSubPerm J eJ τ)
        invFun := fun π ↦ π.trans (liftSubPerm J eJ τ).symm
        left_inv := fun π ↦ by ext x; simp
        right_inv := fun π ↦ by ext x; simp }
    rw [← eqv.sum_comp (fun π ↦ boolDist fu (switchList (pull π) fu))]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    dsimp [eqv]; rw [hpull_lift]
  have hsum_τ :
      (Nat.factorial k : ℝ) *
        (∑ π : Equiv.Perm (Fin n), boolDist fu (switchList (pull π) fu)) =
      (Nat.factorial n : ℝ) *
        ∑ τ : Equiv.Perm (Fin k), boolDist fu (switchList ((List.finRange k).map τ) fu) := by
    calc (Nat.factorial k : ℝ) *
          (∑ π : Equiv.Perm (Fin n), boolDist fu (switchList (pull π) fu))
        = ∑ τ : Equiv.Perm (Fin k),
            ∑ π : Equiv.Perm (Fin n), boolDist fu (switchList (pull π) fu) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]
      _ = ∑ τ : Equiv.Perm (Fin k),
            ∑ π : Equiv.Perm (Fin n), boolDist fu (switchList ((pull π).map τ) fu) :=
          Finset.sum_congr rfl fun τ _ ↦ hinv_τ τ
      _ = ∑ π : Equiv.Perm (Fin n),
            ∑ τ : Equiv.Perm (Fin k), boolDist fu (switchList ((pull π).map τ) fu) :=
          Finset.sum_comm
      _ = ∑ π : Equiv.Perm (Fin n),
            ∑ σ : Equiv.Perm (Fin k), boolDist fu (switchList ((List.finRange k).map σ) fu) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          let eqv_k : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
            { toFun := fun τ ↦ (γ π).trans τ
              invFun := fun σ ↦ (γ π).symm.trans σ
              left_inv := fun τ ↦ by ext r; simp
              right_inv := fun σ ↦ by ext r; simp }
          rw [← eqv_k.sum_comp
            (fun σ ↦ boolDist fu (switchList ((List.finRange k).map σ) fu))]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          dsimp [eqv_k]; rw [hpull_eq_γ π, List.map_map]
      _ = (Nat.factorial n : ℝ) *
            ∑ σ : Equiv.Perm (Fin k), boolDist fu (switchList ((List.finRange k).map σ) fu) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]
  rw [avgSwitchDist, div_eq_div_iff hfac_n.ne' hfac_k.ne']
  linarith

private lemma avgSwitchDist_concat_eq {n : ℕ} (f : Ω[Fin n] → Bool) :
    cubeExpect (fun s : Ω[Fin n] ↦
      (∑ π : Equiv.Perm (Fin n),
        boolDist f (switchList
          ((((List.finRange n).map π).filter (fun i ↦ !(s i))) ++
           (((List.finRange n).map π).filter (fun i ↦ s i))) f)) /
        (Nat.factorial n : ℝ)) = avgSwitchDist f := by
  have hπ_sum :
      cubeExpect (fun s : Ω[Fin n] ↦
        (∑ π : Equiv.Perm (Fin n),
          boolDist f (switchList
            ((((List.finRange n).map π).filter (fun i ↦ !(s i))) ++
             (((List.finRange n).map π).filter (fun i ↦ s i))) f)) /
          (Nat.factorial n : ℝ)) =
      (∑ π : Equiv.Perm (Fin n),
        cubeExpect (fun s : Ω[Fin n] ↦
          boolDist f (switchList
            ((((List.finRange n).map π).filter (fun i ↦ !(s i))) ++
             (((List.finRange n).map π).filter (fun i ↦ s i))) f))) /
        (Nat.factorial n : ℝ) := by
    simp_rw [div_eq_inv_mul]; rw [cubeExpect_smul, cubeExpect_sum]
  rw [hπ_sum]
  have hreidx : ∀ π : Equiv.Perm (Fin n),
      cubeExpect (fun s : Ω[Fin n] ↦
        boolDist f (switchList
          ((((List.finRange n).map π).filter (fun i ↦ !(s i))) ++
           (((List.finRange n).map π).filter (fun i ↦ s i))) f)) =
      cubeExpect (fun m : Ω[Fin n] ↦
        boolDist f (switchList
          ((((List.finRange n).filter (fun r ↦ !(m r))) ++
            ((List.finRange n).filter (fun r ↦ m r))).map π) f)) := fun π ↦ by
    rw [← cubeExpect_comp_cubeCongr π]
    refine congr_arg cubeExpect (funext fun m ↦ ?_)
    have hf1 : ((List.finRange n).map π).filter (fun i ↦ !(cubeCongr π m i)) =
        ((List.finRange n).filter (fun r ↦ !(m r))).map π := by
      rw [List.filter_map]; exact congr_arg (List.map π) (List.filter_congr fun r _ ↦ by simp)
    have hf2 : ((List.finRange n).map π).filter (fun i ↦ cubeCongr π m i) =
        ((List.finRange n).filter (fun r ↦ m r)).map π := by
      rw [List.filter_map]; exact congr_arg (List.map π) (List.filter_congr fun r _ ↦ by simp)
    rw [hf1, hf2, List.map_append]
  simp_rw [hreidx]
  rw [← cubeExpect_sum]
  simp_rw [div_eq_inv_mul]
  rw [← cubeExpect_smul]
  have hconst_m : ∀ m : Ω[Fin n],
      (Nat.factorial n : ℝ)⁻¹ *
        (∑ π : Equiv.Perm (Fin n),
          boolDist f (switchList
            ((((List.finRange n).filter (fun r ↦ !(m r))) ++
              ((List.finRange n).filter (fun r ↦ m r))).map π) f)) =
        avgSwitchDist f := fun m ↦ by
    let Lm : List (Fin n) :=
      ((List.finRange n).filter (fun r ↦ !(m r))) ++ ((List.finRange n).filter (fun r ↦ m r))
    have hnd : Lm.Nodup := by
      dsimp [Lm]
      refine List.Nodup.append ((List.nodup_finRange n).filter _)
        ((List.nodup_finRange n).filter _) ?_
      intro r hr1 hr2; rw [List.mem_filter] at hr1 hr2; cases m r <;> simp_all
    have hmem : ∀ r : Fin n, r ∈ Lm := fun r ↦ by
      dsimp [Lm]; rw [List.mem_append, List.mem_filter, List.mem_filter]
      cases hmr : m r
      · exact Or.inl ⟨List.mem_finRange r, by simp⟩
      · exact Or.inr ⟨List.mem_finRange r, rfl⟩
    let σm : Equiv.Perm (Fin n) := permOfFullList Lm hnd hmem
    have hLm : Lm = (List.finRange n).map σm := (map_permOfFullList Lm hnd hmem).symm
    change (Nat.factorial n : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Fin n), boolDist f (switchList (Lm.map π) f)) = avgSwitchDist f
    simp_rw [hLm, List.map_map]
    let eqv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun π ↦ σm.trans π
        invFun := fun π ↦ σm.symm.trans π
        left_inv := fun π ↦ by ext r; simp
        right_inv := fun π ↦ by ext r; simp }
    have hsum : (∑ π : Equiv.Perm (Fin n),
        boolDist f (switchList ((List.finRange n).map (π ∘ σm)) f)) =
        ∑ π : Equiv.Perm (Fin n), boolDist f (switchList ((List.finRange n).map π) f) := by
      rw [← eqv.sum_comp (fun π ↦ boolDist f (switchList ((List.finRange n).map π) f))]
      rfl
    rw [hsum, avgSwitchDist, div_eq_inv_mul]
  rw [funext hconst_m, cubeExpect_const]

private lemma boolDist_switchList_concat_antipodal_le {n : ℕ} (L : List (Fin n))
    (s : Ω[Fin n]) (f : Ω[Fin n] → Bool) :
    boolDist f (switchList (L.filter (fun i ↦ !(s i)) ++ L.filter (fun i ↦ s i)) f) ≤
      boolDist f (switchList (L.filter (fun i ↦ s i)) f) +
        boolDist (switchList (L.filter (fun i ↦ s i)) f)
          (switchList (L.filter (fun i ↦ antipodal s i)) f) := by
  let L₁ := L.filter (fun i ↦ s i)
  let L₂ := L.filter (fun i ↦ !(s i))
  have hidem : switchList L₁ (switchList L₁ f) = switchList L₁ f := switchList_idem L₁ f
  have hcontr : boolDist (switchList L₁ f) (switchList L₁ (switchList L₂ f)) ≤
      boolDist (switchList L₁ f) (switchList L₂ f) := by
    simpa only [hidem] using boolDist_switchList_le L₁ (switchList L₁ f) (switchList L₂ f)
  have htri := (boolDist_triangle f (switchList L₁ f)
    (switchList L₁ (switchList L₂ f))).trans (add_le_add le_rfl hcontr)
  rwa [← switchList_append] at htri

private lemma cubeExpect_sum_antipodal_switchList_le {n : ℕ} (f : Ω[Fin n] → Bool) :
    cubeExpect (fun s : Ω[Fin n] ↦
      (∑ π : Equiv.Perm (Fin n),
        boolDist (switchList (((List.finRange n).map π).filter (fun i ↦ s i)) f)
          (switchList (((List.finRange n).map π).filter (fun i ↦ antipodal s i)) f)) /
        (Nat.factorial n : ℝ)) ≤
      32 * cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hswap :
      cubeExpect (fun s : Ω[Fin n] ↦
        (∑ π : Equiv.Perm (Fin n),
          boolDist (switchList (((List.finRange n).map π).filter (fun i ↦ s i)) f)
            (switchList (((List.finRange n).map π).filter (fun i ↦ antipodal s i)) f)) /
          (Nat.factorial n : ℝ)) =
      (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        cubeExpect (fun s : Ω[Fin n] ↦
          boolDist (switchList (((List.finRange n).map π).filter (fun i ↦ s i)) f)
            (switchList (((List.finRange n).map π).filter (fun i ↦ antipodal s i)) f)) := by
    rw [← cubeExpect_sum, ← cubeExpect_smul]
    exact congr_arg cubeExpect (funext fun s ↦ div_eq_inv_mul _ _)
  rw [hswap, inv_mul_le_iff₀ hfac_pos]
  calc (∑ π : Equiv.Perm (Fin n),
        cubeExpect (fun s : Ω[Fin n] ↦
          boolDist (switchList (((List.finRange n).map π).filter (fun i ↦ s i)) f)
            (switchList (((List.finRange n).map π).filter (fun i ↦ antipodal s i)) f)))
      ≤ ∑ _ : Equiv.Perm (Fin n), 32 * cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) :=
        Finset.sum_le_sum fun π _ ↦
          boolDist_switchList_antipodal_le ((List.nodup_finRange n).map π.injective)
            (fun i ↦ List.mem_map.mpr ⟨π.symm i, List.mem_finRange _, π.apply_symm_apply i⟩) f
    _ = (Nat.factorial n : ℝ) *
          (32 * cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]

private lemma avgSwitchDist_triangle_step {n : ℕ} (f : Ω[Fin n] → Bool) :
    avgSwitchDist f ≤
      cubeExpect (fun s : Ω[Fin n] ↦
        cubeExpect (fun u : Ω[↥((boolSupport s)ᶜ)] ↦
          avgSwitchDist (fun z : Ω[Fin (Fintype.card ↥(boolSupport s))] ↦
            f (subcubeMerge (boolSupport s)
              (cubeCongr (Fintype.equivFin ↥(boolSupport s)).symm z) u)))) +
      32 * cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  have hfac_nn : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := Nat.cast_nonneg _
  rw [← avgSwitchDist_concat_eq f]
  refine (cubeExpect_mono (g := fun s : Ω[Fin n] ↦
    (∑ π : Equiv.Perm (Fin n),
      boolDist f (switchList (((List.finRange n).map π).filter (fun i ↦ s i)) f)) /
      (Nat.factorial n : ℝ) +
    (∑ π : Equiv.Perm (Fin n),
      boolDist (switchList (((List.finRange n).map π).filter (fun i ↦ s i)) f)
        (switchList (((List.finRange n).map π).filter (fun i ↦ antipodal s i)) f)) /
      (Nat.factorial n : ℝ)) fun s ↦ ?_).trans ?_
  · rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun π _ ↦ boolDist_switchList_concat_antipodal_le _ s f) hfac_nn
  · rw [cubeExpect_add, congr_arg cubeExpect (funext (avgSwitchDist_filter_eq f))]
    exact add_le_add le_rfl (cubeExpect_sum_antipodal_switchList_le f)

private lemma cubeExpect_sqrt_inter_boolSupport_le {n : ℕ} (S : Finset (Fin n)) :
    cubeExpect (fun s : Ω[Fin n] ↦ Real.sqrt ((S ∩ boolSupport s).card : ℝ)) ≤
      (1 / Real.sqrt 2) * Real.sqrt (S.card : ℝ) := by
  have hvar := cubeVar_nonneg (fun s : Ω[Fin n] ↦ Real.sqrt ((S ∩ boolSupport s).card : ℝ))
  rw [cubeVar_eq_sub] at hvar
  simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hvar
  have hexp_card : cubeExpect (fun s : Ω[Fin n] ↦ ((S ∩ boolSupport s).card : ℝ)) =
      (1 / 2 : ℝ) * (S.card : ℝ) := by
    have hpt : (fun s : Ω[Fin n] ↦ ((S ∩ boolSupport s).card : ℝ)) =
        fun s ↦ ∑ i ∈ S, (s i).toReal := funext fun s ↦ by
      have h1 : ((S ∩ boolSupport s).card : ℝ) =
          ∑ i ∈ S, (if i ∈ boolSupport s then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]; rfl
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mem_boolSupport_iff]; cases s i <;> simp
    rw [hpt, cubeExpect_sum]
    have hcoord : ∀ i ∈ S, cubeExpect (fun s : Ω[Fin n] ↦ (s i).toReal) = 1 / 2 := fun i _ ↦ by
      rw [cubeExpect_split_coord i]
      have hconst : (fun s : Ω[Fin n] ↦
          (((@Function.update (Fin n) (fun _ ↦ Bool) (Classical.decEq (Fin n)) s i false i).toReal +
            (@Function.update (Fin n) (fun _ ↦ Bool) (Classical.decEq (Fin n)) s i true i).toReal) /
            2)) = fun _ ↦ (1 / 2 : ℝ) := funext fun _ ↦ by simp
      rw [hconst, cubeExpect_const]
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp_card] at hvar
  have hsq : (cubeExpect (fun s : Ω[Fin n] ↦ Real.sqrt ((S ∩ boolSupport s).card : ℝ))) ^ 2 ≤
      ((1 / Real.sqrt 2) * Real.sqrt (S.card : ℝ)) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

private lemma avgSwitchDist_le_320_mul :
    ∀ (n : ℕ) (f : Ω[Fin n] → Bool),
      avgSwitchDist f ≤ 320 * cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f
    by_cases hn4 : n ≤ 4
    · exact avgSwitchDist_le_of_le_four hn4 f
    · have hn5 : 5 ≤ n := by omega
      let T : ℝ := cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ))
      have hT_nn : 0 ≤ T := cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
      let φ : Ω[Fin n] → ℝ := fun s ↦
        cubeExpect (fun u : Ω[↥((boolSupport s)ᶜ)] ↦
          avgSwitchDist (fun z : Ω[Fin (Fintype.card ↥(boolSupport s))] ↦
            f (subcubeMerge (boolSupport s)
              (cubeCongr (Fintype.equivFin ↥(boolSupport s)).symm z) u)))
      have htri : avgSwitchDist f ≤ cubeExpect φ + 32 * T := avgSwitchDist_triangle_step f
      rcases le_or_gt ((1 / 10 : ℝ) * avgSwitchDist f) (32 * T) with hcase1 | hcase2
      · linarith
      · have hφ_ge : (9 / 10 : ℝ) * avgSwitchDist f ≤ cubeExpect φ := by linarith
        let sTop : Ω[Fin n] := fun _ ↦ true
        let U : Finset Ω[Fin n] := @Finset.univ Ω[Fin n] instFintypeBoolCube
        have htop_mem : sTop ∈ U := @Finset.mem_univ Ω[Fin n] instFintypeBoolCube sTop
        have hφ_top : φ sTop = avgSwitchDist f := by
          dsimp [φ]; rw [← avgSwitchDist_filter_eq f sTop]
          have hflt_top : ∀ π : Equiv.Perm (Fin n),
              ((List.finRange n).map π).filter (fun i ↦ sTop i) = (List.finRange n).map π :=
            fun π ↦ List.filter_eq_self.mpr fun _ _ ↦ rfl
          simp_rw [hflt_top]; rfl
        have hsplit_top : cubeExpect φ =
            (∑ s ∈ U.erase sTop, φ s) / (2 : ℝ) ^ n + avgSwitchDist f / (2 : ℝ) ^ n := by
          rw [cubeExpect_def, Fintype.card_fin,
            ← Finset.add_sum_erase U φ htop_mem, hφ_top, add_div, add_comm]
        have hpow_ge : (32 : ℝ) ≤ (2 : ℝ) ^ n := by
          calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
            _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hn5
        have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 32 := by
          simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hpow_ge
        have hrest_ge : (4 / 5 : ℝ) * avgSwitchDist f ≤
            (∑ s ∈ U.erase sTop, φ s) / (2 : ℝ) ^ n := by
          have h1 : avgSwitchDist f / (2 : ℝ) ^ n ≤ (1 / 32 : ℝ) * avgSwitchDist f := by
            rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hinv_le (avgSwitchDist_nonneg f)
          linarith
        have hφ_ih : ∀ s ∈ U.erase sTop,
            φ s ≤ 320 * cubeExpect (fun x : Ω[Fin n] ↦
              Real.sqrt ((negSensitiveCoords f x ∩ boolSupport s).card : ℝ)) := fun s hs ↦ by
          have hs_ne : s ≠ sTop := (Finset.mem_erase.mp hs).1
          have hcard_lt : Fintype.card ↥(boolSupport s) < n := by
            rw [Fintype.card_coe]
            have hle : (boolSupport s).card ≤ n := by
              simpa only [Fintype.card_fin] using (boolSupport s).card_le_univ
            refine lt_of_le_of_ne hle fun heq ↦ hs_ne ?_
            have huniv : boolSupport s = Finset.univ :=
              Finset.eq_univ_of_card (boolSupport s) (by simpa [Fintype.card_fin] using heq)
            ext i; exact mem_boolSupport_iff.mp (huniv ▸ Finset.mem_univ i)
          dsimp [φ]
          refine (cubeExpect_mono fun u ↦
            ih (Fintype.card ↥(boolSupport s)) hcard_lt _).trans_eq ?_
          rw [cubeExpect_smul]; congr 1
          rw [cubeExpect_subcubeMerge (boolSupport s)]
          refine congr_arg cubeExpect (funext fun u ↦ ?_)
          rw [← cubeExpect_comp_cubeCongr (Fintype.equivFin ↥(boolSupport s)).symm]
          exact congr_arg cubeExpect (funext fun z ↦ by rw [negSensitivity_subcubeMerge_cubeCongr])
        have hrest_le :
            (∑ s ∈ U.erase sTop, φ s) / (2 : ℝ) ^ n ≤ 320 * (1 / Real.sqrt 2) * T := by
          have hle_univ :
              (∑ s ∈ U.erase sTop, φ s) / (2 : ℝ) ^ n ≤
                cubeExpect (fun s : Ω[Fin n] ↦
                  320 * cubeExpect (fun x : Ω[Fin n] ↦
                    Real.sqrt ((negSensitiveCoords f x ∩ boolSupport s).card : ℝ))) := by
            rw [cubeExpect_def, Fintype.card_fin]
            refine div_le_div_of_nonneg_right ((Finset.sum_le_sum hφ_ih).trans ?_) (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset sTop U)
              fun _ _ _ ↦ mul_nonneg (by norm_num) (cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _)
          refine hle_univ.trans ?_
          rw [cubeExpect_smul]
          have hcomm_sx :
              cubeExpect (fun s : Ω[Fin n] ↦
                cubeExpect (fun x : Ω[Fin n] ↦
                  Real.sqrt ((negSensitiveCoords f x ∩ boolSupport s).card : ℝ))) =
              cubeExpect (fun x : Ω[Fin n] ↦
                cubeExpect (fun s : Ω[Fin n] ↦
                  Real.sqrt ((negSensitiveCoords f x ∩ boolSupport s).card : ℝ))) := by
            simp_rw [cubeExpect_def, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hcomm_sx, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (cubeExpect_mono fun x ↦
            cubeExpect_sqrt_inter_boolSupport_le (negSensitiveCoords f x)).trans_eq ?_
          rw [cubeExpect_smul]; simp_rw [← negSensitivity_def]; rfl
        have hcomb := hrest_ge.trans hrest_le
        have h54_le : (5 / 4 : ℝ) * (1 / Real.sqrt 2) ≤ 1 := by
          have hsq : ((5 / 4 : ℝ) * (1 / Real.sqrt 2)) ^ 2 ≤ 1 ^ 2 := by
            rw [mul_pow, div_pow, div_pow, Real.sq_sqrt zero_le_two]; norm_num
          exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg zero_le_one))
        have hfinal : avgSwitchDist f ≤ ((5 / 4 : ℝ) * (1 / Real.sqrt 2)) * (320 * T) := by
          linarith
        exact hfinal.trans (mul_le_of_le_one_left (by positivity) h54_le)

/-- **Quantitative Directed Talagrand Sensitivity Inequality**: for every dimension $n \in
\mathbb{N}$ and every Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$,
$\frac{1}{320}\,\varepsilon(f) \le \mathbb{E}_x[\sqrt{\mathrm{sens}^-_f(x)}]$. -/
theorem one_over_320_directed_talagrand_sensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) :
    (1 / 320 : ℝ) * monoDist f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  have h := (monoDist_le_avgSwitchDist f).trans (avgSwitchDist_le_320_mul n f)
  linarith

end StrongInduction

end BooleanFunction

end
