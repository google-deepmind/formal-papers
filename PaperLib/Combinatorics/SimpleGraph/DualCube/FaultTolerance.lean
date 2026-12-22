module

public import PaperLib.Combinatorics.SimpleGraph.DualCube.Basic
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity
public import PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Fault Tolerance and Component Connectivity of Dual-Cube Graphs

This module establishes the Angjeli--Cheng--Liptak linear fault-tolerance theorem,
$r$-component connectivity upper bounds, sharpness of the linear fault-tolerance threshold, and
concrete low-dimensional witnesses for `SimpleGraph.dualCubeGraph n` ($D_n$).

## Main declarations

* `SimpleGraph.dualCubeGraph_angjeli_cheng_liptak`: deleting at most
  `k * n - k * (k + 1) / 2` vertices from $D_n$ (`3 ≤ n`, `1 ≤ k ≤ n - 1`) leaves either a
  connected graph or a giant component of size `≥ k` together with at most `k - 1` outside
  vertices.
* `SimpleGraph.componentConnectivity_le_dualCubeGraph`: upper bound
  `cκ_{r+1}(D_n) ≤ r * n - r * (r + 1) / 2 + 1` for `2 ≤ n` and `1 ≤ r ≤ n - 1`.
* `SimpleGraph.exists_card_dualCubeGraph_component_eq`: sharpness of the Angjeli--Cheng--Liptak
  threshold via a `k`-vertex star component whose external neighborhood has size
  `k * n - k * (k + 1) / 2 + 1`.
* Concrete witnesses on $D_2$, $D_3$, and $D_4$:
  `SimpleGraph.componentConnectivity_dualCubeGraph_two_two`,
  `SimpleGraph.dualCubeGraph_two_witness`, `SimpleGraph.dualCubeGraph_three_acl_witness`,
  `SimpleGraph.dualCubeGraph_four_witness`.

## References

* Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng, *Two kinds of generalized connectivity of dual cubes*,
  arXiv:1803.10414 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Isoperimetric and Superadditivity Arithmetic Helpers -/

section ArithmeticHelpers

private lemma two_dvd_mul_succ (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t + 1), by ring⟩
  · exact ⟨(2 * t + 1) * (t + 1), by ring⟩

private lemma two_dvd_pred_mul (k : ℕ) : 2 ∣ (k - 1) * k := by
  rcases k with _ | m
  · simp
  · simpa [Nat.mul_comm] using two_dvd_mul_succ m

private lemma two_mul_isoperim_int {m r : ℕ} (hr : r ≤ m + 1) :
    2 * (hypercubeIsoperimBound m r : ℤ) =
      2 * (r : ℤ) * ((m : ℤ) + 1) - (r : ℤ) * ((r : ℤ) + 1) + 2 := by
  obtain ⟨q, hq⟩ := two_dvd_mul_succ r
  have hle : q ≤ r * (m + 1) := by
    have h1 : r * (r + 1) ≤ r * (2 * (m + 1)) := Nat.mul_le_mul_left r (by omega)
    rw [hq] at h1; linarith
  have hnat : hypercubeIsoperimBound m r = r * (m + 1) - q + 1 := by
    rw [hypercubeIsoperimBound_def, hq, Nat.mul_div_cancel_left _ (by decide)]
  zify [hle] at hnat ⊢; linarith

private lemma isoperim_mono {m r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2m : r₂ ≤ m + 1) :
    hypercubeIsoperimBound m r₁ ≤ hypercubeIsoperimBound m r₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · zify
    have h1 := two_mul_isoperim_int (h12.trans h2m)
    have h2 := two_mul_isoperim_int h2m
    have hprod : (0 : ℤ) ≤ ((r₂ : ℤ) - (r₁ : ℤ)) * (2 * (m : ℤ) + 1 - (r₁ : ℤ) - (r₂ : ℤ)) :=
      mul_nonneg (by zify at hlt; linarith) (by zify at hlt h2m; linarith)
    linarith

private lemma isoperim_add_eq {m x y : ℕ} (hxy : x + y ≤ m + 1) :
    hypercubeIsoperimBound m x + hypercubeIsoperimBound m y =
      hypercubeIsoperimBound m (x + y) + x * y + 1 := by
  zify
  have hx := two_mul_isoperim_int (m := m) (r := x) (by omega)
  have hy := two_mul_isoperim_int (m := m) (r := y) (by omega)
  have hz := two_mul_isoperim_int (m := m) (r := x + y) hxy
  push_cast at hz; linarith

private lemma isoperim_pred_add_self {n x : ℕ} (hn : 3 ≤ n) (hx : x ≤ n - 1) :
    hypercubeIsoperimBound (n - 2) x + x = hypercubeIsoperimBound (n - 1) x := by
  zify
  have h1 := two_mul_isoperim_int (m := n - 2) (r := x) (by omega)
  have h2 := two_mul_isoperim_int (m := n - 1) (r := x) (by omega)
  have hn1 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
  rw [hn1] at h1; rw [hn2] at h2; linarith

private lemma isoperim_pred_add_eq {n x y : ℕ} (hn : 3 ≤ n) (hxy : x + y ≤ n - 1) :
    (hypercubeIsoperimBound (n - 2) x : ℤ) + (hypercubeIsoperimBound (n - 2) y : ℤ) =
      (hypercubeIsoperimBound (n - 1) (x + y) : ℤ) + ((x : ℤ) - 1) * ((y : ℤ) - 1) := by
  have hx := isoperim_pred_add_self hn (x := x) (by omega)
  have hy := isoperim_pred_add_self hn (x := y) (by omega)
  have hadd := isoperim_add_eq (m := n - 1) (x := x) (y := y) (by omega)
  zify at hx hy hadd; linarith

private lemma isoperim_le_two_pow {m : ℕ} (hm : 1 ≤ m) :
    hypercubeIsoperimBound m m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h | h
    · cases h; decide
    · have him := ih (by omega)
      have hlt := Nat.lt_two_pow_self (n := m)
      have hstep : hypercubeIsoperimBound (m + 1) (m + 1) =
          hypercubeIsoperimBound m m + (m + 1) := by
        zify
        have ha := two_mul_isoperim_int (m := m) (r := m) (by omega)
        have hb := two_mul_isoperim_int (m := m + 1) (r := m + 1) (by omega)
        push_cast at hb; linarith
      rw [hstep, pow_succ']; omega

private lemma isoperim_min_add {m x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    hypercubeIsoperimBound m (min (x + y) m) ≤
      hypercubeIsoperimBound m (min x m) + hypercubeIsoperimBound m (min y m) := by
  by_cases hxm : m ≤ x
  · rw [Nat.min_eq_right hxm, Nat.min_eq_right (by omega : m ≤ x + y)]; omega
  · by_cases hym : m ≤ y
    · rw [Nat.min_eq_right hym, Nat.min_eq_right (by omega : m ≤ x + y)]; omega
    · push Not at hxm hym
      rw [Nat.min_eq_left hxm.le, Nat.min_eq_left hym.le]
      by_cases hsum : x + y ≤ m
      · rw [Nat.min_eq_left hsum, isoperim_add_eq (by omega)]; omega
      · push Not at hsum
        rw [Nat.min_eq_right hsum.le]
        have hmono : hypercubeIsoperimBound m (m - x) ≤ hypercubeIsoperimBound m y :=
          isoperim_mono (by omega) (by omega)
        have hadd := isoperim_add_eq (m := m) (x := x) (y := m - x) (by omega)
        have hsum_eq : x + (m - x) = m := by omega
        rw [hsum_eq] at hadd; omega

private lemma isoperim_min_sum {m : ℕ} {ι : Type*} (S : Finset ι)
    (hS : S.Nonempty) (a : ι → ℕ) (ha : ∀ i ∈ S, 1 ≤ a i) :
    hypercubeIsoperimBound m (min (∑ i ∈ S, a i) m) ≤
      ∑ i ∈ S, hypercubeIsoperimBound m (min (a i) m) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have haS : ∀ j ∈ S, 1 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      have h1 : 1 ≤ a i := ha i (Finset.mem_insert_self i S)
      have h2 : 1 ≤ ∑ j ∈ S, a j := by
        obtain ⟨j₀, hj₀⟩ := hSne
        exact (haS j₀ hj₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀)
      have ihS := ih hSne haS
      have hstep := isoperim_min_add (m := m) h1 h2
      omega

private lemma lt_two_pow_pred {n : ℕ} (hn : 3 ≤ n) : n < 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]; omega

private lemma nat_mul_pred_div_two_lt_two_pow {n : ℕ} (hn : 3 ≤ n) :
    n * (n - 1) / 2 < 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    simp only [Nat.add_sub_cancel]
    obtain ⟨q, hq⟩ := two_dvd_pred_mul k
    have hq' : k * (k - 1) = 2 * q := by linarith
    have h1 : (k + 1) * k = 2 * (q + k) := by
      rcases k with _ | m
      · omega
      · simp only [Nat.add_sub_cancel] at hq' ⊢; linarith
    have hlt := lt_two_pow_pred hk
    have hdivq : q < 2 ^ (k - 1) := by
      rw [hq', Nat.mul_div_cancel_left _ (by decide)] at ih; exact ih
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    rw [h1, Nat.mul_div_cancel_left _ (by decide), hpow]
    omega

private lemma isoperim_pred_le_half {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    k * n - k * (k + 1) / 2 ≤ n * (n - 1) / 2 := by
  have hmono := isoperim_mono (m := n - 1) hk (by omega)
  obtain ⟨q, hq⟩ := two_dvd_pred_mul n
  have hq' : n * (n - 1) = 2 * q := by linarith
  have htop : hypercubeIsoperimBound (n - 1) (n - 1) = q + 1 := by
    zify
    have ht := two_mul_isoperim_int (m := n - 1) (r := n - 1) (by omega)
    have hn1 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
    rw [hn1] at ht; zify at hq'; linarith
  have hdiv : n * (n - 1) / 2 = q := by rw [hq', Nat.mul_div_cancel_left _ (by decide)]
  have hkval : hypercubeIsoperimBound (n - 1) k = k * n - k * (k + 1) / 2 + 1 := by
    rw [hypercubeIsoperimBound_def]
    have hm : n - 1 + 1 = n := by omega
    rw [hm]
  omega

end ArithmeticHelpers

/-! ### 2. Angjeli--Cheng--Liptak Linear Fault Tolerance -/

section AngjeliChengLiptak

private lemma connected_induce_cluster_sdiff {n : ℕ} (hn : 3 ≤ n) (cls : Bool)
    (tag : Fin (n - 1) → Bool) {T : Set (DualCubeVertex n)}
    (hT : (T ∩ dualCubeCluster n cls tag).ncard < n - 1) :
    ((dualCubeGraph n).induce (dualCubeCluster n cls tag ∩ Tᶜ)).Connected ∧
      (dualCubeCluster n cls tag ∩ Tᶜ).Nonempty := by
  let C : Set (DualCubeVertex n) := dualCubeCluster n cls tag
  let φ := dualCubeClusterIso n cls tag
  let S : Set (Fin (n - 1) → Bool) := φ '' {x : ↥C | x.val ∈ T}
  have hS_ncard : S.ncard = (T ∩ C).ncard := by
    rw [Set.ncard_image_of_injective _ φ.injective]
    have himg : (Subtype.val '' {x : ↥C | x.val ∈ T}) = T ∩ C := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_inter_iff]
      exact ⟨by rintro ⟨a, haC, haT, rfl⟩; exact ⟨haT, haC⟩,
        fun ⟨haT, haC⟩ ↦ ⟨v, haC, haT, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hS_lt : S.ncard < n - 1 := hS_ncard ▸ hT
  have hS_enc : S.encard < (n - 1 : ℕ∞) := by
    rw [← (Set.toFinite S).cast_ncard_eq]; exact_mod_cast hS_lt
  have hpre : ((hypercubeGraph (n - 1)).induce Sᶜ).Preconnected :=
    (isVertexConnected_iff.1 (isVertexConnected_hypercubeGraph (n - 1))).2 hS_enc
  have hSc_ne : Sᶜ.Nonempty := by
    classical
    let Sf := (Set.toFinite S).toFinset
    have hcard : Sf.card < (Finset.univ : Finset (Fin (n - 1) → Bool)).card := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
      have hsf : Sf.card = S.ncard := by
        rw [← Set.ncard_coe_finset Sf, Set.Finite.coe_toFinset]
      have hlt2 : n - 1 < 2 ^ (n - 1) := (by omega : n - 1 < n).trans (lt_two_pow_pred hn)
      exact hsf ▸ hS_lt.trans hlt2
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨y, fun h ↦ hy ((Set.Finite.mem_toFinset _).2 h)⟩
  have hconnQ : ((hypercubeGraph (n - 1)).induce Sᶜ).Connected :=
    (connected_iff _).2 ⟨hpre, ⟨hSc_ne.some, hSc_ne.some_mem⟩⟩
  let ψ : (dualCubeGraph n).induce (C ∩ Tᶜ) ≃g (hypercubeGraph (n - 1)).induce Sᶜ :=
    { toFun := fun x ↦ ⟨φ ⟨x.val, x.property.1⟩, fun hmem ↦ by
        obtain ⟨y, hy, hyeq⟩ := hmem
        have hyeq' : y.val = x.val := congrArg (fun z : ↥C ↦ z.val) (φ.injective hyeq)
        exact x.property.2 (hyeq' ▸ hy)⟩
      invFun := fun z ↦ ⟨(φ.symm z.val).val, (φ.symm z.val).property, fun hTmem ↦
        z.property ⟨φ.symm z.val, hTmem, by simp⟩⟩
      left_inv := fun x ↦
        Subtype.ext (congrArg (fun z : ↥C ↦ z.val) (φ.symm_apply_apply ⟨x.val, x.property.1⟩))
      right_inv := fun z ↦ Subtype.ext (φ.apply_symm_apply z.val)
      map_rel_iff' := fun {u v} ↦ φ.map_rel_iff }
  have hconnC : ((dualCubeGraph n).induce (C ∩ Tᶜ)).Connected := ψ.connected_iff.2 hconnQ
  obtain ⟨x₀⟩ := hconnC.nonempty
  exact ⟨hconnC, ⟨x₀.val, x₀.property⟩⟩

private lemma exists_intact_cluster_false {n : ℕ} (hn : 3 ≤ n) {T : Set (DualCubeVertex n)}
    (hT : T.ncard ≤ n * (n - 1) / 2) :
    ∃ tag : Fin (n - 1) → Bool, (T ∩ dualCubeCluster n false tag).ncard < n - 1 := by
  classical
  let Tf := (Set.toFinite T).toFinset
  let Ctag (tag : Fin (n - 1) → Bool) : Finset (DualCubeVertex n) :=
    Tf.filter (· ∈ dualCubeCluster n false tag)
  have hCtag_card (tag : Fin (n - 1) → Bool) :
      (Ctag tag).card = (T ∩ dualCubeCluster n false tag).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v
    simp only [Ctag, Tf, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_inter_iff]
  let B : Finset (Fin (n - 1) → Bool) :=
    Finset.univ.filter fun tag ↦ n - 1 ≤ (T ∩ dualCubeCluster n false tag).ncard
  have hdisj : (B : Set (Fin (n - 1) → Bool)).PairwiseDisjoint Ctag := fun t₁ _ t₂ _ hne ↦
    Finset.disjoint_left.2 fun v hv₁ hv₂ ↦
      Set.disjoint_left.1 (dualCubeCluster_disjoint (Or.inr hne))
        (Finset.mem_filter.1 hv₁).2 (Finset.mem_filter.1 hv₂).2
  have hsum : B.card * (n - 1) ≤ T.ncard := by
    calc B.card * (n - 1)
        = ∑ _tag ∈ B, (n - 1) := by simp
      _ ≤ ∑ tag ∈ B, (Ctag tag).card := Finset.sum_le_sum fun tag htag ↦ by
          rw [hCtag_card]; exact (Finset.mem_filter.1 htag).2
      _ = (B.biUnion Ctag).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Tf.card := Finset.card_le_card (Finset.biUnion_subset.2 fun tag _ ↦
          Finset.filter_subset _ Tf)
      _ = T.ncard := by rw [← Set.ncard_coe_finset Tf, Set.Finite.coe_toFinset]
  have hB_lt : B.card < (Finset.univ : Finset (Fin (n - 1) → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
    have hmul : B.card * (n - 1) ≤ n * (n - 1) / 2 := hsum.trans hT
    have h2mul : 2 * B.card * (n - 1) ≤ n * (n - 1) := calc
      2 * B.card * (n - 1) = 2 * (B.card * (n - 1)) := by ring
      _ ≤ 2 * (n * (n - 1) / 2) := Nat.mul_le_mul_left 2 hmul
      _ ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 2
    have hBn : 2 * B.card ≤ n := Nat.le_of_mul_le_mul_right h2mul (by omega)
    have hlt := lt_two_pow_pred hn
    omega
  obtain ⟨tag, -, htag⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
  refine ⟨tag, ?_⟩
  by_contra! hge
  exact htag (Finset.mem_filter.2 ⟨Finset.mem_univ tag, hge⟩)

private lemma exists_bridge_class1 {n : ℕ} {T : Set (DualCubeVertex n)}
    (hT : T.ncard < 2 ^ (n - 1)) (a b : Fin (n - 1) → Bool) :
    ∃ y : Fin (n - 1) → Bool,
      T ∩ dualCubeCluster n true y = ∅ ∧ (y, a, false) ∉ T ∧ (y, b, false) ∉ T := by
  classical
  let Tf := (Set.toFinite T).toFinset
  let Bad : Finset (Fin (n - 1) → Bool) :=
    Finset.univ.filter fun y ↦
      (∃ w ∈ Tf, w ∈ dualCubeCluster n true y) ∨ (y, a, false) ∈ Tf ∨ (y, b, false) ∈ Tf
  let f : (Fin (n - 1) → Bool) → DualCubeVertex n := fun y ↦
    if (y, a, false) ∈ Tf then (y, a, false)
    else if (y, b, false) ∈ Tf then (y, b, false)
    else if h : ∃ w ∈ Tf, w ∈ dualCubeCluster n true y then h.choose
    else (y, a, false)
  have hf_fst (y : Fin (n - 1) → Bool) : (f y).1 = y := by
    dsimp only [f]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · exact (mem_dualCubeCluster_true.1 h3.choose_spec.2).2
    · rfl
  have hf_inj : Function.Injective f := fun y₁ y₂ h ↦ by
    have h' := congrArg Prod.fst h; rwa [hf_fst, hf_fst] at h'
  have hf_mem (y : Fin (n - 1) → Bool) (hy : y ∈ Bad) : f y ∈ Tf := by
    have hy' := (Finset.mem_filter.1 hy).2
    dsimp only [f]
    split_ifs with h1 h2 h3
    · exact h1
    · exact h2
    · exact h3.choose_spec.1
    · rcases hy' with h3' | h1' | h2'
      · exact absurd h3' h3
      · exact absurd h1' h1
      · exact absurd h2' h2
  have hBad_lt : Bad.card < (Finset.univ : Finset (Fin (n - 1) → Bool)).card := by
    calc Bad.card
        = (Bad.image f).card := (Finset.card_image_of_injective Bad hf_inj).symm
      _ ≤ Tf.card := Finset.card_le_card (Finset.image_subset_iff.2 hf_mem)
      _ = T.ncard := by rw [← Set.ncard_coe_finset Tf, Set.Finite.coe_toFinset]
      _ < 2 ^ (n - 1) := hT
      _ = (Finset.univ : Finset (Fin (n - 1) → Bool)).card := by simp [Fintype.card_pi]
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
  have hnot : ¬ ((∃ w ∈ Tf, w ∈ dualCubeCluster n true y) ∨
      (y, a, false) ∈ Tf ∨ (y, b, false) ∈ Tf) :=
    fun h ↦ hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩)
  push Not at hnot
  refine ⟨y, ?_, fun h ↦ hnot.2.1 ((Set.Finite.mem_toFinset _).2 h),
    fun h ↦ hnot.2.2 ((Set.Finite.mem_toFinset _).2 h)⟩
  ext w
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hwT hwC
  exact hnot.1 w ((Set.Finite.mem_toFinset _).2 hwT) hwC

private lemma exists_bridge_class0 {n : ℕ} {T : Set (DualCubeVertex n)}
    (hT : T.ncard < 2 ^ (n - 1)) (a b : Fin (n - 1) → Bool) :
    ∃ x : Fin (n - 1) → Bool,
      T ∩ dualCubeCluster n false x = ∅ ∧ (a, x, true) ∉ T ∧ (b, x, true) ∉ T := by
  let T' : Set (DualCubeVertex n) := dualCubeClassSwapIso n '' T
  have hT' : T'.ncard < 2 ^ (n - 1) := by
    rwa [Set.ncard_image_of_injective _ (dualCubeClassSwapIso n).injective]
  obtain ⟨x, hx_emp, hx_a, hx_b⟩ := exists_bridge_class1 hT' a b
  refine ⟨x, ?_, fun h ↦ hx_a ⟨(a, x, true), h, rfl⟩, fun h ↦ hx_b ⟨(b, x, true), h, rfl⟩⟩
  ext w
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hwT hwC
  have hwC' : dualCubeClassSwapIso n w ∈ dualCubeCluster n true x := by
    have := dualCubeClassSwapIso_image_cluster n false x
    rw [Bool.not_false] at this
    exact this ▸ ⟨w, hwC, rfl⟩
  have : dualCubeClassSwapIso n w ∈ T' ∩ dualCubeCluster n true x := ⟨⟨w, hwT, rfl⟩, hwC'⟩
  rw [hx_emp] at this; exact this

private lemma isoperim_cluster_bound {n : ℕ} (hn : 3 ≤ n) (cls : Bool) (tag : Fin (n - 1) → Bool)
    {T U V_big : Set (DualCubeVertex n)}
    (hpart : ∀ v, v ∈ T ∨ v ∈ U ∨ v ∈ V_big)
    (hTU : Disjoint T U) (hTV : Disjoint T V_big) (hUV : Disjoint U V_big)
    (hnoedge : ∀ u ∈ U, ∀ w ∈ V_big, ¬ (dualCubeGraph n).Adj u w)
    (hU : (U ∩ dualCubeCluster n cls tag).Nonempty) :
    hypercubeIsoperimBound (n - 1) (min (U ∩ dualCubeCluster n cls tag).ncard (n - 1)) ≤
      (T ∩ dualCubeCluster n cls tag).ncard + (U ∩ dualCubeCluster n cls tag).ncard := by
  classical
  let C := dualCubeCluster n cls tag
  let Cf := (Set.toFinite C).toFinset
  let φ := dualCubeClusterIso n cls tag
  let mapSet (X : Set (DualCubeVertex n)) : Finset (Fin (n - 1) → Bool) :=
    (Cf.filter (· ∈ X)).attach.image
      fun v ↦ φ ⟨v.val, (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 v.property).1⟩
  have hcard_eq (X : Set (DualCubeVertex n)) : (mapSet X).card = (X ∩ C).ncard := by
    have hinj : Function.Injective (fun v : {w : DualCubeVertex n // w ∈ Cf.filter (· ∈ X)} ↦
        φ ⟨v.val, (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 v.property).1⟩) :=
      fun a b h ↦ Subtype.ext (congrArg (fun z : ↥C ↦ z.val) (φ.injective h))
    dsimp only [mapSet]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, ← Set.ncard_coe_finset]
    congr 1; ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Cf, Set.Finite.mem_toFinset, Set.mem_inter_iff]
    exact and_comm
  have hmem_iff (X : Set (DualCubeVertex n)) (x : Fin (n - 1) → Bool) :
      x ∈ mapSet X ↔ (φ.symm x).val ∈ X := by
    simp only [mapSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Cf, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨v, hv, hfx⟩
      have heq : φ.symm x = ⟨v, hv.1⟩ := φ.symm_apply_eq.2 hfx.symm
      rw [heq]; exact hv.2
    · intro hxX
      exact ⟨(φ.symm x).val, ⟨(φ.symm x).property, hxX⟩, φ.apply_symm_apply x⟩
  have hsum_sdiff : (Finset.univ \ (mapSet U ∪ mapSet V_big)).card = (T ∩ C).ncard := by
    rw [← hcard_eq T]
    congr 1; ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and, hmem_iff]
    constructor
    · rintro ⟨hnU, hnV⟩
      rcases hpart (φ.symm x).val with hT | hU' | hV'
      · exact hT
      · exact absurd hU' hnU
      · exact absurd hV' hnV
    · intro hT'
      exact ⟨fun hU' ↦ Set.disjoint_left.1 hTU hT' hU',
        fun hV' ↦ Set.disjoint_left.1 hTV hT' hV'⟩
  by_cases hV : (V_big ∩ C).Nonempty
  · have hAne : (mapSet U).Nonempty := by
      obtain ⟨u, huU, huC⟩ := hU
      exact ⟨φ ⟨u, huC⟩, (hmem_iff U _).2 (by simpa using huU)⟩
    have hBne : (mapSet V_big).Nonempty := by
      obtain ⟨w, hwV, hwC⟩ := hV
      exact ⟨φ ⟨w, hwC⟩, (hmem_iff V_big _).2 (by simpa using hwV)⟩
    have hdisj : Disjoint (mapSet U) (mapSet V_big) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV; rw [hmem_iff] at hxU hxV
      exact Set.disjoint_left.1 hUV hxU hxV
    have hno : ∀ a ∈ mapSet U, ∀ b ∈ mapSet V_big, ¬ (hypercubeGraph (n - 1)).Adj a b := by
      intro a ha b hb hadj; rw [hmem_iff] at ha hb
      exact hnoedge (φ.symm a).val ha (φ.symm b).val hb (φ.symm.map_rel_iff.2 hadj)
    have hbound := hypercubeGraph_card_sdiff_add_le (m := n - 1) (by omega) hAne hBne hdisj hno
    rw [hsum_sdiff, hcard_eq U] at hbound
    simpa [hypercubeIsoperimBound_def] using hbound
  · have hdisjTU : Disjoint (mapSet T) (mapSet U) := by
      rw [Finset.disjoint_left]; intro x hxT hxU; rw [hmem_iff] at hxT hxU
      exact Set.disjoint_left.1 hTU hxT hxU
    have hunion : mapSet T ∪ mapSet U = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, hmem_iff]
      rcases hpart (φ.symm x).val with hT' | hU' | hV'
      · exact Or.inl hT'
      · exact Or.inr hU'
      · exact absurd ⟨(φ.symm x).val, hV', (φ.symm x).property⟩ hV
    have htot : (T ∩ C).ncard + (U ∩ C).ncard = 2 ^ (n - 1) := by
      rw [← hcard_eq T, ← hcard_eq U, ← Finset.card_union_of_disjoint hdisjTU, hunion,
        Finset.card_univ, Fintype.card_pi]; simp
    have hmono := isoperim_mono (m := n - 1) (min_le_right (U ∩ C).ncard (n - 1)) (by omega)
    have hpow := isoperim_le_two_pow (m := n - 1) (by omega)
    change hypercubeIsoperimBound (n - 1) (min (U ∩ C).ncard (n - 1)) ≤
      (T ∩ C).ncard + (U ∩ C).ncard
    omega

private lemma cluster_filter_card {n : ℕ} (X : Set (DualCubeVertex n)) (cls : Bool)
    (tag : Fin (n - 1) → Bool) :
    ((Set.toFinite X).toFinset.filter (· ∈ dualCubeCluster n cls tag)).card =
      (X ∩ dualCubeCluster n cls tag).ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v
  simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff]

private lemma cluster_biUnion_card {n : ℕ} (Xf : Finset (DualCubeVertex n)) (cls : Bool)
    (I : Finset (Fin (n - 1) → Bool)) :
    (I.biUnion fun tag ↦ Xf.filter (· ∈ dualCubeCluster n cls tag)).card =
      ∑ tag ∈ I, (Xf.filter (· ∈ dualCubeCluster n cls tag)).card := by
  refine Finset.card_biUnion fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.2 fun v hv₁ hv₂ ↦ ?_
  exact Set.disjoint_left.1 (dualCubeCluster_disjoint (Or.inr hne))
    (Finset.mem_filter.1 hv₁).2 (Finset.mem_filter.1 hv₂).2

private lemma outside_cluster_bound {n : ℕ} {T U V_big : Set (DualCubeVertex n)}
    (hpart : ∀ v, v ∈ T ∨ v ∈ U ∨ v ∈ V_big)
    (hnoedge : ∀ u ∈ U, ∀ w ∈ V_big, ¬ (dualCubeGraph n).Adj u w)
    (cls : Bool) (I J : Finset (Fin (n - 1) → Bool))
    (hUJ : ∀ v ∈ U, v.2.2 = !cls → dualCubeTag v ∈ J) :
    let Uf := (Set.toFinite U).toFinset
    let Tf := (Set.toFinite T).toFinset
    let outSet := I.biUnion fun tag ↦
      ((Uf.filter (· ∈ dualCubeCluster n cls tag)).filter
        fun w ↦ dualCubeTag (dualCubeOutside w) ∉ J).image dualCubeOutside
    outSet ⊆ Tf ∧
      (∀ v ∈ outSet, v.2.2 = !cls ∧ dualCubeTag v ∉ J) ∧
      ∑ tag ∈ I, ((Uf.filter (· ∈ dualCubeCluster n cls tag)).card - J.card) ≤ outSet.card := by
  classical
  dsimp only
  let Uf := (Set.toFinite U).toFinset
  let Tf := (Set.toFinite T).toFinset
  let outPiece (tag : Fin (n - 1) → Bool) :=
    ((Uf.filter (· ∈ dualCubeCluster n cls tag)).filter
      fun w ↦ dualCubeTag (dualCubeOutside w) ∉ J).image dualCubeOutside
  let outSet := I.biUnion outPiece
  have hmem_prop : ∀ v ∈ outSet, v ∈ T ∧ v.2.2 = !cls ∧ dualCubeTag v ∉ J := by
    intro v hv
    obtain ⟨tag, _, hv_tag⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv_tag
    have hw' := Finset.mem_filter.1 hw
    have hwU : w ∈ U := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hw'.1).1
    have hwC := (Finset.mem_filter.1 hw'.1).2
    have hcls : (dualCubeOutside w).2.2 = !cls := by simp [(mem_dualCubeCluster.1 hwC).1]
    have hnotJ : dualCubeTag (dualCubeOutside w) ∉ J := hw'.2
    have hnV : dualCubeOutside w ∉ V_big := fun hvV ↦
      hnoedge w hwU (dualCubeOutside w) hvV (adj_dualCubeOutside w)
    have hnU : dualCubeOutside w ∉ U := fun hvU ↦ hnotJ (hUJ _ hvU hcls)
    rcases hpart (dualCubeOutside w) with h1 | h2 | h3
    · exact ⟨h1, hcls, hnotJ⟩
    · exact absurd h2 hnU
    · exact absurd h3 hnV
  have hsub : outSet ⊆ Tf := fun v hv ↦ (Set.Finite.mem_toFinset _).2 (hmem_prop v hv).1
  have hprop : ∀ v ∈ outSet, v.2.2 = !cls ∧ dualCubeTag v ∉ J := fun v hv ↦ (hmem_prop v hv).2
  have hdisj : (I : Set (Fin (n - 1) → Bool)).PairwiseDisjoint outPiece := fun t₁ _ t₂ _ hne ↦
    Finset.disjoint_left.2 fun v hv₁ hv₂ ↦ by
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1 hv₁
      obtain ⟨w₂, hw₂, heq⟩ := Finset.mem_image.1 hv₂
      have hw12 : w₁ = w₂ := dualCubeOutside_injective n heq.symm
      subst hw12
      exact Set.disjoint_left.1 (dualCubeCluster_disjoint (Or.inr hne))
        (Finset.mem_filter.1 (Finset.mem_filter.1 hw₁).1).2
        (Finset.mem_filter.1 (Finset.mem_filter.1 hw₂).1).2
  have hcard_le : ∑ tag ∈ I, ((Uf.filter (· ∈ dualCubeCluster n cls tag)).card - J.card) ≤
      outSet.card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_le_sum fun tag _ ↦ ?_
    rw [Finset.card_image_of_injective _ (dualCubeOutside_injective n)]
    let Ctag := Uf.filter (· ∈ dualCubeCluster n cls tag)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Ctag)
      (fun w ↦ dualCubeTag (dualCubeOutside w) ∈ J)
    have hinj : Set.InjOn (fun w ↦ dualCubeTag (dualCubeOutside w))
        ((Ctag.filter fun w ↦ dualCubeTag (dualCubeOutside w) ∈ J) : Set _) :=
      (dualCubeOutside_injOn_tag n cls tag).mono fun w hw ↦
        (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2
    have hle_J : (Ctag.filter fun w ↦ dualCubeTag (dualCubeOutside w) ∈ J).card ≤ J.card :=
      Finset.card_le_card_of_injOn (fun w ↦ dualCubeTag (dualCubeOutside w))
        (fun w hw ↦ (Finset.mem_filter.1 hw).2) hinj
    dsimp only [Ctag] at hsplit hle_J
    omega
  exact ⟨hsub, hprop, hcard_le⟩

private lemma acl_four_cases {n k T_ncard : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {I₀ I₁ : Finset (Fin (n - 1) → Bool)} (hIne : I₀.Nonempty ∨ I₁.Nonempty)
    (a t b s : (Fin (n - 1) → Bool) → ℕ)
    (ha_pos : ∀ i ∈ I₀, 1 ≤ a i) (hb_pos : ∀ j ∈ I₁, 1 ≤ b j)
    (ht_broken : ∀ i ∈ I₀, n - 1 ≤ t i) (hs_broken : ∀ j ∈ I₁, n - 1 ≤ s j)
    (ha_iso : ∀ i ∈ I₀, hypercubeIsoperimBound (n - 1) (min (a i) (n - 1)) ≤ t i + a i)
    (hb_iso : ∀ j ∈ I₁, hypercubeIsoperimBound (n - 1) (min (b j) (n - 1)) ≤ s j + b j)
    (hU_ge : k ≤ ∑ i ∈ I₀, a i + ∑ j ∈ I₁, b j)
    (hT_lower : ∑ i ∈ I₀, (t i + (a i - I₁.card)) + ∑ j ∈ I₁, (s j + (b j - I₀.card)) ≤
      T_ncard) :
    hypercubeIsoperimBound (n - 1) k ≤ T_ncard := by
  rcases I₁.eq_empty_or_nonempty with hI1_emp | hI1_ne
  · have hI0_ne : I₀.Nonempty :=
      hIne.elim id fun h ↦ absurd h (Finset.not_nonempty_iff_eq_empty.2 hI1_emp)
    have hA_ge : k ≤ ∑ i ∈ I₀, a i := by
      rw [hI1_emp, Finset.sum_empty, add_zero] at hU_ge; exact hU_ge
    have hstep1 := isoperim_mono (m := n - 1) (le_min hA_ge hkn) (by omega)
    have hstep2 := isoperim_min_sum (m := n - 1) I₀ hI0_ne a ha_pos
    have hstep3 : ∑ i ∈ I₀, hypercubeIsoperimBound (n - 1) (min (a i) (n - 1)) ≤
        ∑ i ∈ I₀, (t i + (a i - I₁.card)) :=
      Finset.sum_le_sum fun i hi ↦ by
        rw [hI1_emp, Finset.card_empty, Nat.sub_zero]; exact ha_iso i hi
    exact hstep1.trans (hstep2.trans (hstep3.trans (by omega)))
  · rcases I₀.eq_empty_or_nonempty with hI0_emp | hI0_ne
    · have hB_ge : k ≤ ∑ j ∈ I₁, b j := by
        rw [hI0_emp, Finset.sum_empty, zero_add] at hU_ge; exact hU_ge
      have hstep1 := isoperim_mono (m := n - 1) (le_min hB_ge hkn) (by omega)
      have hstep2 := isoperim_min_sum (m := n - 1) I₁ hI1_ne b hb_pos
      have hstep3 : ∑ j ∈ I₁, hypercubeIsoperimBound (n - 1) (min (b j) (n - 1)) ≤
          ∑ j ∈ I₁, (s j + (b j - I₀.card)) :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [hI0_emp, Finset.card_empty, Nat.sub_zero]; exact hb_iso j hj
      exact hstep1.trans (hstep2.trans (hstep3.trans (by omega)))
    · by_cases hbig : (∃ i ∈ I₀, n - 1 ≤ a i) ∨ (∃ j ∈ I₁, n - 1 ≤ b j)
      · rcases hbig with ⟨i₀, hi₀, hai₀⟩ | ⟨j₀, hj₀, hbj₀⟩
        · have hiso := ha_iso i₀ hi₀; rw [Nat.min_eq_right hai₀] at hiso
          have hmono := isoperim_mono (m := n - 1) hkn (by omega)
          have hs_sum : I₁.card * (n - 1) ≤ ∑ j ∈ I₁, s j := by
            calc I₁.card * (n - 1) = ∑ _j ∈ I₁, (n - 1) := by simp
              _ ≤ ∑ j ∈ I₁, s j := Finset.sum_le_sum fun j hj ↦ hs_broken j hj
          have hi0_le : t i₀ + (a i₀ - I₁.card) ≤ ∑ i ∈ I₀, (t i + (a i - I₁.card)) :=
            Finset.single_le_sum (f := fun i ↦ t i + (a i - I₁.card))
              (fun _ _ ↦ Nat.zero_le _) hi₀
          have hs_le : ∑ j ∈ I₁, s j ≤ ∑ j ∈ I₁, (s j + (b j - I₀.card)) :=
            Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _
          have hsub : (a i₀ : ℤ) - (I₁.card : ℤ) ≤ ((a i₀ - I₁.card : ℕ) : ℤ) := by omega
          have hqn : (I₁.card : ℤ) ≤ (I₁.card : ℤ) * ((n - 1 : ℕ) : ℤ) := by
            have h1 : 1 ≤ n - 1 := by omega
            nlinarith
          zify at hiso hmono hs_sum hi0_le hs_le hT_lower ⊢
          linarith
        · have hiso := hb_iso j₀ hj₀; rw [Nat.min_eq_right hbj₀] at hiso
          have hmono := isoperim_mono (m := n - 1) hkn (by omega)
          have ht_sum : I₀.card * (n - 1) ≤ ∑ i ∈ I₀, t i := by
            calc I₀.card * (n - 1) = ∑ _i ∈ I₀, (n - 1) := by simp
              _ ≤ ∑ i ∈ I₀, t i := Finset.sum_le_sum fun i hi ↦ ht_broken i hi
          have hj0_le : s j₀ + (b j₀ - I₀.card) ≤ ∑ j ∈ I₁, (s j + (b j - I₀.card)) :=
            Finset.single_le_sum (f := fun j ↦ s j + (b j - I₀.card))
              (fun _ _ ↦ Nat.zero_le _) hj₀
          have ht_le : ∑ i ∈ I₀, t i ≤ ∑ i ∈ I₀, (t i + (a i - I₁.card)) :=
            Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _
          have hsub : (b j₀ : ℤ) - (I₀.card : ℤ) ≤ ((b j₀ - I₀.card : ℕ) : ℤ) := by omega
          have hpn : (I₀.card : ℤ) ≤ (I₀.card : ℤ) * ((n - 1 : ℕ) : ℤ) := by
            have h1 : 1 ≤ n - 1 := by omega
            nlinarith
          zify at hiso hmono ht_sum hj0_le ht_le hT_lower ⊢
          linarith
      · push Not at hbig
        have ha_lt : ∀ i ∈ I₀, a i ≤ n - 2 := fun i hi ↦ by have := hbig.1 i hi; omega
        have hb_lt : ∀ j ∈ I₁, b j ≤ n - 2 := fun j hj ↦ by have := hbig.2 j hj; omega
        have htg : ∀ i ∈ I₀, hypercubeIsoperimBound (n - 2) (a i) ≤ t i := fun i hi ↦ by
          have h1 := ha_iso i hi; rw [Nat.min_eq_left (by have := ha_lt i hi; omega)] at h1
          have h2 := isoperim_pred_add_self hn (x := a i) (by have := ha_lt i hi; omega)
          omega
        have hsg : ∀ j ∈ I₁, hypercubeIsoperimBound (n - 2) (b j) ≤ s j := fun j hj ↦ by
          have h1 := hb_iso j hj; rw [Nat.min_eq_left (by have := hb_lt j hj; omega)] at h1
          have h2 := isoperim_pred_add_self hn (x := b j) (by have := hb_lt j hj; omega)
          omega
        let A := ∑ i ∈ I₀, a i
        let B := ∑ j ∈ I₁, b j
        have hA_pos : 1 ≤ A := by
          obtain ⟨i₀, hi₀⟩ := hI0_ne
          exact (ha_pos i₀ hi₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀)
        have hB_pos : 1 ≤ B := by
          obtain ⟨j₀, hj₀⟩ := hI1_ne
          exact (hb_pos j₀ hj₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀)
        have hsum_gA : hypercubeIsoperimBound (n - 2) (min A (n - 2)) ≤ ∑ i ∈ I₀, t i :=
          (isoperim_min_sum (m := n - 2) I₀ hI0_ne a ha_pos).trans
            ((Finset.sum_le_sum fun i hi ↦ by rw [Nat.min_eq_left (ha_lt i hi)]).trans
              (Finset.sum_le_sum htg))
        have hsum_gB : hypercubeIsoperimBound (n - 2) (min B (n - 2)) ≤ ∑ j ∈ I₁, s j :=
          (isoperim_min_sum (m := n - 2) I₁ hI1_ne b hb_pos).trans
            ((Finset.sum_le_sum fun j hj ↦ by rw [Nat.min_eq_left (hb_lt j hj)]).trans
              (Finset.sum_le_sum hsg))
        let A' := min A (n - 2)
        let B' := min B (n - 2)
        have hA'1 : 1 ≤ A' := le_min hA_pos (by omega)
        have hB'1 : 1 ≤ B' := le_min hB_pos (by omega)
        have hcomb : hypercubeIsoperimBound (n - 1) k ≤
            hypercubeIsoperimBound (n - 2) A' + hypercubeIsoperimBound (n - 2) B' := by
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · have hmA := isoperim_mono (m := n - 2) hA'1 (by omega)
            have hmB := isoperim_mono (m := n - 2) hB'1 (by omega)
            simp only [hypercubeIsoperimBound_def] at hmA hmB ⊢; omega
          · have hAB' : k ≤ A' + B' := by omega
            let A'' := min A' (k - 1)
            let B'' := k - A''
            have hA''1 : 1 ≤ A'' := le_min hA'1 (by omega)
            have hB''1 : 1 ≤ B'' := by omega
            have hmA := isoperim_mono (m := n - 2) (min_le_left A' (k - 1)) (by omega)
            have hmB := isoperim_mono (m := n - 2) (by omega : B'' ≤ B') (by omega)
            have hadd := isoperim_pred_add_eq (x := A'') (y := B'') hn (by omega)
            have hk_eq : A'' + B'' = k := by omega
            rw [hk_eq] at hadd
            have hnonneg : (0 : ℤ) ≤ ((A'' : ℤ) - 1) * ((B'' : ℤ) - 1) :=
              mul_nonneg (by zify at hA''1; linarith) (by zify at hB''1; linarith)
            zify at hmA hmB ⊢; linarith
        have ht_le : ∑ i ∈ I₀, t i ≤ ∑ i ∈ I₀, (t i + (a i - I₁.card)) :=
          Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _
        have hs_le : ∑ j ∈ I₁, s j ≤ ∑ j ∈ I₁, (s j + (b j - I₀.card)) :=
          Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _
        exact hcomb.trans ((Nat.add_le_add hsum_gA hsum_gB).trans
          ((Nat.add_le_add ht_le hs_le).trans hT_lower))

/-- **Angjeli--Cheng--Liptak linear fault-tolerance theorem** for `dualCubeGraph n`:
for `3 ≤ n` and `1 ≤ k ≤ n - 1`, deleting a set `T` of at most `k * n - k * (k + 1) / 2` vertices
from `dualCubeGraph n` leaves either a connected induced subgraph or a connected component `C` of
size `≥ k` such that all remaining vertices outside `C` have cardinality at most `k - 1`. -/
theorem dualCubeGraph_angjeli_cheng_liptak {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {T : Set (DualCubeVertex n)} (hT : T.ncard ≤ k * n - k * (k + 1) / 2) :
    ((dualCubeGraph n).induce Tᶜ).Connected ∨
      ∃ C : ((dualCubeGraph n).induce Tᶜ).ConnectedComponent,
        ({v : ↥Tᶜ | ((dualCubeGraph n).induce Tᶜ).connectedComponentMk v ≠ C}).ncard ≤ k - 1 ∧
        k ≤ ({v : ↥Tᶜ | ((dualCubeGraph n).induce Tᶜ).connectedComponentMk v = C}).ncard := by
  classical
  have hT_half : T.ncard ≤ n * (n - 1) / 2 :=
    hT.trans (isoperim_pred_le_half (by omega) hkn)
  have hT_lt : T.ncard < 2 ^ (n - 1) :=
    hT_half.trans_lt (nat_mul_pred_div_two_lt_two_pow hn)
  obtain ⟨a₀, ha₀⟩ := exists_intact_cluster_false hn hT_half
  obtain ⟨y₀, hy₀_emp, hy₀_a₀, -⟩ := exists_bridge_class1 hT_lt a₀ a₀
  let r₀ : DualCubeVertex n := (y₀, a₀, true)
  have hr₀_mem : r₀ ∈ dualCubeCluster n true y₀ := by simp [r₀]
  have hr₀_notT : r₀ ∉ T := fun h ↦ by
    have : r₀ ∈ T ∩ dualCubeCluster n true y₀ := ⟨h, hr₀_mem⟩
    rw [hy₀_emp] at this; exact this
  let G := (dualCubeGraph n).induce Tᶜ
  let C_big : G.ConnectedComponent := G.connectedComponentMk ⟨r₀, hr₀_notT⟩
  have hreach_cluster_eq {cls : Bool} {tag : Fin (n - 1) → Bool}
      (hint : (T ∩ dualCubeCluster n cls tag).ncard < n - 1)
      {u v : DualCubeVertex n} (huC : u ∈ dualCubeCluster n cls tag) (huT : u ∈ Tᶜ)
      (hvC : v ∈ dualCubeCluster n cls tag) (hvT : v ∈ Tᶜ) :
      G.connectedComponentMk ⟨u, huT⟩ = G.connectedComponentMk ⟨v, hvT⟩ := by
    obtain ⟨w⟩ := (connected_induce_cluster_sdiff hn cls tag hint).1 ⟨u, huC, huT⟩ ⟨v, hvC, hvT⟩
    let incl : (dualCubeGraph n).induce (dualCubeCluster n cls tag ∩ Tᶜ) →g G :=
      ⟨fun x ↦ ⟨x.val, x.property.2⟩, fun h ↦ h⟩
    exact ConnectedComponent.eq.2 ⟨w.map incl⟩
  have hint0_eq : ∀ {a : Fin (n - 1) → Bool}
      (ha : (T ∩ dualCubeCluster n false a).ncard < n - 1)
      {u : DualCubeVertex n} (huC : u ∈ dualCubeCluster n false a) (huT : u ∈ Tᶜ),
      G.connectedComponentMk ⟨u, huT⟩ = C_big := by
    intro a ha u huC huT
    obtain ⟨y, hy_emp, hy_a, hy_a₀⟩ := exists_bridge_class1 hT_lt a a₀
    have hy_int : (T ∩ dualCubeCluster n true y).ncard < n - 1 := by
      rw [hy_emp, Set.ncard_empty]; omega
    have hy_a_T : (y, a, true) ∉ T := fun h ↦ by
      have : (y, a, true) ∈ T ∩ dualCubeCluster n true y := ⟨h, by simp⟩
      rw [hy_emp] at this; exact this
    have hy_a₀_T : (y, a₀, true) ∉ T := fun h ↦ by
      have : (y, a₀, true) ∈ T ∩ dualCubeCluster n true y := ⟨h, by simp⟩
      rw [hy_emp] at this; exact this
    have h1 := hreach_cluster_eq ha huC huT (by simp : (y, a, false) ∈ _) hy_a
    have h2 : G.Adj ⟨(y, a, false), hy_a⟩ ⟨(y, a, true), hy_a_T⟩ := by
      change (dualCubeGraph n).Adj (y, a, false) (y, a, true); simp
    have h3 := hreach_cluster_eq hy_int (by simp : (y, a, true) ∈ _) hy_a_T
      (by simp : (y, a₀, true) ∈ _) hy_a₀_T
    have h4 : G.Adj ⟨(y, a₀, true), hy_a₀_T⟩ ⟨(y, a₀, false), hy_a₀⟩ := by
      change (dualCubeGraph n).Adj (y, a₀, true) (y, a₀, false); simp
    have h5 := hreach_cluster_eq ha₀ (by simp : (y, a₀, false) ∈ _) hy_a₀
      (by simp : (y₀, a₀, false) ∈ _) hy₀_a₀
    have h6 : G.Adj ⟨(y₀, a₀, false), hy₀_a₀⟩ ⟨r₀, hr₀_notT⟩ := by
      change (dualCubeGraph n).Adj (y₀, a₀, false) (y₀, a₀, true); simp
    exact h1.trans ((ConnectedComponent.eq.2 h2.reachable).trans (h3.trans
      ((ConnectedComponent.eq.2 h4.reachable).trans
        (h5.trans (ConnectedComponent.eq.2 h6.reachable)))))
  have hint1_eq : ∀ {b : Fin (n - 1) → Bool}
      (hb : (T ∩ dualCubeCluster n true b).ncard < n - 1)
      {u : DualCubeVertex n} (huC : u ∈ dualCubeCluster n true b) (huT : u ∈ Tᶜ),
      G.connectedComponentMk ⟨u, huT⟩ = C_big := by
    intro b hb u huC huT
    obtain ⟨x, hx_emp, hx_b, hx_y₀⟩ := exists_bridge_class0 hT_lt b y₀
    have hx_int : (T ∩ dualCubeCluster n false x).ncard < n - 1 := by
      rw [hx_emp, Set.ncard_empty]; omega
    have hx_b_T : (b, x, false) ∉ T := fun h ↦ by
      have : (b, x, false) ∈ T ∩ dualCubeCluster n false x := ⟨h, by simp⟩
      rw [hx_emp] at this; exact this
    have hx_y₀_T : (y₀, x, false) ∉ T := fun h ↦ by
      have : (y₀, x, false) ∈ T ∩ dualCubeCluster n false x := ⟨h, by simp⟩
      rw [hx_emp] at this; exact this
    have hy₀_int : (T ∩ dualCubeCluster n true y₀).ncard < n - 1 := by
      rw [hy₀_emp, Set.ncard_empty]; omega
    have h1 := hreach_cluster_eq hb huC huT (by simp : (b, x, true) ∈ _) hx_b
    have h2 : G.Adj ⟨(b, x, true), hx_b⟩ ⟨(b, x, false), hx_b_T⟩ := by
      change (dualCubeGraph n).Adj (b, x, true) (b, x, false); simp
    have h3 := hreach_cluster_eq hx_int (by simp : (b, x, false) ∈ _) hx_b_T
      (by simp : (y₀, x, false) ∈ _) hx_y₀_T
    have h4 : G.Adj ⟨(y₀, x, false), hx_y₀_T⟩ ⟨(y₀, x, true), hx_y₀⟩ := by
      change (dualCubeGraph n).Adj (y₀, x, false) (y₀, x, true); simp
    have h5 := hreach_cluster_eq hy₀_int (by simp : (y₀, x, true) ∈ _) hx_y₀ hr₀_mem hr₀_notT
    exact h1.trans ((ConnectedComponent.eq.2 h2.reachable).trans
      (h3.trans ((ConnectedComponent.eq.2 h4.reachable).trans h5)))
  let U : Set (DualCubeVertex n) := {v | ∃ hv : v ∈ Tᶜ, G.connectedComponentMk ⟨v, hv⟩ ≠ C_big}
  let V_big : Set (DualCubeVertex n) := {v | ∃ hv : v ∈ Tᶜ, G.connectedComponentMk ⟨v, hv⟩ = C_big}
  have hU_ncard : U.ncard = ({v : ↥Tᶜ | G.connectedComponentMk v ≠ C_big}).ncard := by
    have himg : Subtype.val '' {v : ↥Tᶜ | G.connectedComponentMk v ≠ C_big} = U := by
      ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, U]
      exact ⟨by rintro ⟨a, haT, haC, rfl⟩; exact ⟨haT, haC⟩, fun ⟨hvT, hvC⟩ ↦ ⟨v, hvT, hvC, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hV_ncard : V_big.ncard = ({v : ↥Tᶜ | G.connectedComponentMk v = C_big}).ncard := by
    have himg : Subtype.val '' {v : ↥Tᶜ | G.connectedComponentMk v = C_big} = V_big := by
      ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, V_big]
      exact ⟨by rintro ⟨a, haT, haC, rfl⟩; exact ⟨haT, haC⟩, fun ⟨hvT, hvC⟩ ↦ ⟨v, hvT, hvC, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hV_ge_k : k ≤ V_big.ncard := by
    have hsub : dualCubeCluster n true y₀ ⊆ V_big := fun w hw ↦ by
      have hwT : w ∈ Tᶜ := fun h ↦ by
        have : w ∈ T ∩ dualCubeCluster n true y₀ := ⟨h, hw⟩
        rw [hy₀_emp] at this; exact this
      have hy₀_int : (T ∩ dualCubeCluster n true y₀).ncard < n - 1 := by
        rw [hy₀_emp, Set.ncard_empty]; omega
      exact ⟨hwT, hint1_eq hy₀_int hw hwT⟩
    have hcard_le := Set.ncard_le_ncard hsub (Set.toFinite V_big)
    rw [ncard_dualCubeCluster] at hcard_le
    exact (hkn.trans (by have := lt_two_pow_pred hn; omega)).trans hcard_le
  rcases eq_or_ne U ∅ with hUemp | hUne
  · refine Or.inl ((connected_iff _).2 ⟨fun u v ↦ ?_, ⟨⟨r₀, hr₀_notT⟩⟩⟩)
    have hmk (x : ↥Tᶜ) : G.connectedComponentMk x = C_big := by
      by_contra hne
      have hxU : x.val ∈ U := ⟨x.property, hne⟩
      rw [hUemp] at hxU; exact hxU
    exact ConnectedComponent.eq.1 ((hmk u).trans (hmk v).symm)
  · by_cases hUle : U.ncard ≤ k - 1
    · exact Or.inr ⟨C_big, hU_ncard ▸ hUle, hV_ncard ▸ hV_ge_k⟩
    · exfalso
      push Not at hUle
      have hk_le_U : k ≤ U.ncard := by omega
      have hpart : ∀ v, v ∈ T ∨ v ∈ U ∨ v ∈ V_big := fun v ↦ by
        by_cases hvT : v ∈ T
        · exact Or.inl hvT
        · by_cases hmk : G.connectedComponentMk ⟨v, hvT⟩ = C_big
          · exact Or.inr (Or.inr ⟨hvT, hmk⟩)
          · exact Or.inr (Or.inl ⟨hvT, hmk⟩)
      have hTU : Disjoint T U := Set.disjoint_left.2 fun v hvT ⟨hvTc, _⟩ ↦ hvTc hvT
      have hTV : Disjoint T V_big := Set.disjoint_left.2 fun v hvT ⟨hvTc, _⟩ ↦ hvTc hvT
      have hUV : Disjoint U V_big :=
        Set.disjoint_left.2 fun v ⟨_, hne⟩ ⟨_, heq⟩ ↦ hne (by simpa using heq)
      have hnoedge : ∀ u ∈ U, ∀ w ∈ V_big, ¬ (dualCubeGraph n).Adj u w :=
        fun u ⟨huT, hune⟩ w ⟨hwT, hweq⟩ hadj ↦
          hune ((ConnectedComponent.eq.2
            (show G.Adj ⟨u, huT⟩ ⟨w, hwT⟩ from hadj).reachable).trans hweq)
      let Tf := (Set.toFinite T).toFinset
      let Uf := (Set.toFinite U).toFinset
      let I₀ : Finset (Fin (n - 1) → Bool) :=
        Finset.univ.filter fun i ↦ (Uf.filter (· ∈ dualCubeCluster n false i)).Nonempty
      let I₁ : Finset (Fin (n - 1) → Bool) :=
        Finset.univ.filter fun j ↦ (Uf.filter (· ∈ dualCubeCluster n true j)).Nonempty
      let a (i : Fin (n - 1) → Bool) : ℕ := (U ∩ dualCubeCluster n false i).ncard
      let t (i : Fin (n - 1) → Bool) : ℕ := (T ∩ dualCubeCluster n false i).ncard
      let b (j : Fin (n - 1) → Bool) : ℕ := (U ∩ dualCubeCluster n true j).ncard
      let s (j : Fin (n - 1) → Bool) : ℕ := (T ∩ dualCubeCluster n true j).ncard
      have ha_pos : ∀ i ∈ I₀, 1 ≤ a i := fun i hi ↦ by
        obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hi).2
        have hu' := Finset.mem_filter.1 hu
        exact (Set.ncard_pos (Set.toFinite _)).2 ⟨u, (Set.Finite.mem_toFinset _).1 hu'.1, hu'.2⟩
      have hb_pos : ∀ j ∈ I₁, 1 ≤ b j := fun j hj ↦ by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hj).2
        have hw' := Finset.mem_filter.1 hw
        exact (Set.ncard_pos (Set.toFinite _)).2 ⟨w, (Set.Finite.mem_toFinset _).1 hw'.1, hw'.2⟩
      have ht_broken : ∀ i ∈ I₀, n - 1 ≤ t i := fun i hi ↦ by
        by_contra! hlt
        obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hi).2
        have hu' := Finset.mem_filter.1 hu
        obtain ⟨huT, hune⟩ := (Set.Finite.mem_toFinset _).1 hu'.1
        exact hune (hint0_eq hlt hu'.2 huT)
      have hs_broken : ∀ j ∈ I₁, n - 1 ≤ s j := fun j hj ↦ by
        by_contra! hlt
        obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hj).2
        have hw' := Finset.mem_filter.1 hw
        obtain ⟨hwT, hwne⟩ := (Set.Finite.mem_toFinset _).1 hw'.1
        exact hwne (hint1_eq hlt hw'.2 hwT)
      have hU_sum : U.ncard = ∑ i ∈ I₀, a i + ∑ j ∈ I₁, b j := by
        let U0 := I₀.biUnion fun i ↦ Uf.filter (· ∈ dualCubeCluster n false i)
        let U1 := I₁.biUnion fun j ↦ Uf.filter (· ∈ dualCubeCluster n true j)
        have hdisj01 : Disjoint U0 U1 := Finset.disjoint_left.2 fun v hv0 hv1 ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hv0
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hv1
          exact Set.disjoint_left.1 (dualCubeCluster_disjoint (Or.inl Bool.false_ne_true))
            (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
        have hunion : U0 ∪ U1 = Uf := by
          ext v; rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
          constructor
          · rintro (⟨_, _, hv⟩ | ⟨_, _, hv⟩) <;> exact (Finset.mem_filter.1 hv).1
          · intro hvU
            cases hvb : v.2.2
            · have hvC : v ∈ dualCubeCluster n false v.2.1 :=
                mem_dualCubeCluster_false.2 ⟨hvb, rfl⟩
              exact Or.inl ⟨v.2.1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ⟨v, Finset.mem_filter.2 ⟨hvU, hvC⟩⟩⟩, Finset.mem_filter.2 ⟨hvU, hvC⟩⟩
            · have hvC : v ∈ dualCubeCluster n true v.1 :=
                mem_dualCubeCluster_true.2 ⟨hvb, rfl⟩
              exact Or.inr ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ⟨v, Finset.mem_filter.2 ⟨hvU, hvC⟩⟩⟩, Finset.mem_filter.2 ⟨hvU, hvC⟩⟩
        have hU_eq : U.ncard = Uf.card := by
          rw [← Set.ncard_coe_finset Uf, Set.Finite.coe_toFinset]
        rw [hU_eq, ← hunion, Finset.card_union_of_disjoint hdisj01,
          cluster_biUnion_card, cluster_biUnion_card]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ cluster_filter_card U false i
        · exact Finset.sum_congr rfl fun j _ ↦ cluster_filter_card U true j
      have hUI₀ : ∀ v ∈ U, v.2.2 = false → dualCubeTag v ∈ I₀ := fun v hv hcls ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨v, Finset.mem_filter.2
          ⟨(Set.Finite.mem_toFinset _).2 hv, mem_dualCubeCluster.2 ⟨hcls, rfl⟩⟩⟩⟩
      have hUI₁ : ∀ v ∈ U, v.2.2 = true → dualCubeTag v ∈ I₁ := fun v hv hcls ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨v, Finset.mem_filter.2
          ⟨(Set.Finite.mem_toFinset _).2 hv, mem_dualCubeCluster.2 ⟨hcls, rfl⟩⟩⟩⟩
      obtain ⟨hT0out_sub, hT0out_prop, hT0out_card⟩ :=
        outside_cluster_bound hpart hnoedge true I₁ I₀ hUI₀
      obtain ⟨hT1out_sub, hT1out_prop, hT1out_card⟩ :=
        outside_cluster_bound hpart hnoedge false I₀ I₁ hUI₁
      let T0in := I₀.biUnion fun i ↦ Tf.filter (· ∈ dualCubeCluster n false i)
      let T1in := I₁.biUnion fun j ↦ Tf.filter (· ∈ dualCubeCluster n true j)
      let T0out := I₁.biUnion fun j ↦
        ((Uf.filter (· ∈ dualCubeCluster n true j)).filter
          fun w ↦ dualCubeTag (dualCubeOutside w) ∉ I₀).image dualCubeOutside
      let T1out := I₀.biUnion fun i ↦
        ((Uf.filter (· ∈ dualCubeCluster n false i)).filter
          fun v ↦ dualCubeTag (dualCubeOutside v) ∉ I₁).image dualCubeOutside
      have hdisj_0in_0out : Disjoint T0in T0out := Finset.disjoint_left.2 fun v hv1 hv2 ↦ by
        obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.1 hv1
        exact (hT0out_prop v hv2).2 ((mem_dualCubeCluster.1 (Finset.mem_filter.1 hvi).2).2 ▸ hi)
      have hdisj_1in_1out : Disjoint T1in T1out := Finset.disjoint_left.2 fun v hv1 hv2 ↦ by
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv1
        exact (hT1out_prop v hv2).2 ((mem_dualCubeCluster.1 (Finset.mem_filter.1 hvj).2).2 ▸ hj)
      have hdisj_0_1 : Disjoint (T0in ∪ T0out) (T1in ∪ T1out) :=
        Finset.disjoint_left.2 fun v h0 h1 ↦ by
          have hb0 : v.2.2 = false := by
            rcases Finset.mem_union.1 h0 with h | h
            · obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.1 h
              exact (mem_dualCubeCluster_false.1 (Finset.mem_filter.1 hi).2).1
            · exact (hT0out_prop v h).1
          have hb1 : v.2.2 = true := by
            rcases Finset.mem_union.1 h1 with h | h
            · obtain ⟨_, _, hj⟩ := Finset.mem_biUnion.1 h
              exact (mem_dualCubeCluster_true.1 (Finset.mem_filter.1 hj).2).1
            · exact (hT1out_prop v h).1
          exact Bool.false_ne_true (hb0.symm.trans hb1)
      have hT_lower :
          ∑ i ∈ I₀, (t i + (a i - I₁.card)) + ∑ j ∈ I₁, (s j + (b j - I₀.card)) ≤ T.ncard := by
        have hsub : (T0in ∪ T0out) ∪ (T1in ∪ T1out) ⊆ Tf :=
          Finset.union_subset
            (Finset.union_subset (Finset.biUnion_subset.2 fun _ _ ↦ Finset.filter_subset _ Tf)
              hT0out_sub)
            (Finset.union_subset (Finset.biUnion_subset.2 fun _ _ ↦ Finset.filter_subset _ Tf)
              hT1out_sub)
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_0_1,
          Finset.card_union_of_disjoint hdisj_0in_0out,
          Finset.card_union_of_disjoint hdisj_1in_1out,
          ← Set.ncard_coe_finset Tf, Set.Finite.coe_toFinset,
          cluster_biUnion_card, cluster_biUnion_card] at hcard_le
        have hT0in_eq : ∑ i ∈ I₀, (Tf.filter (· ∈ dualCubeCluster n false i)).card =
            ∑ i ∈ I₀, t i := Finset.sum_congr rfl fun i _ ↦ cluster_filter_card T false i
        have hT1in_eq : ∑ j ∈ I₁, (Tf.filter (· ∈ dualCubeCluster n true j)).card =
            ∑ j ∈ I₁, s j := Finset.sum_congr rfl fun j _ ↦ cluster_filter_card T true j
        have hsum0 : ∑ i ∈ I₀, (t i + (a i - I₁.card)) =
            ∑ i ∈ I₀, t i + ∑ i ∈ I₀, (a i - I₁.card) := Finset.sum_add_distrib
        have hsum1 : ∑ j ∈ I₁, (s j + (b j - I₀.card)) =
            ∑ j ∈ I₁, s j + ∑ j ∈ I₁, (b j - I₀.card) := Finset.sum_add_distrib
        have h0_fin : ∑ i ∈ I₀, (a i - I₁.card) ≤ T1out.card :=
          le_trans (Finset.sum_le_sum fun i _ ↦ by rw [cluster_filter_card U false i]) hT1out_card
        have h1_fin : ∑ j ∈ I₁, (b j - I₀.card) ≤ T0out.card :=
          le_trans (Finset.sum_le_sum fun j _ ↦ by rw [cluster_filter_card U true j]) hT0out_card
        omega
      have ha_iso : ∀ i ∈ I₀, hypercubeIsoperimBound (n - 1) (min (a i) (n - 1)) ≤ t i + a i :=
        fun i hi ↦ by
          obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hi).2
          have hu' := Finset.mem_filter.1 hu
          exact isoperim_cluster_bound hn false i hpart hTU hTV hUV hnoedge
            ⟨u, (Set.Finite.mem_toFinset _).1 hu'.1, hu'.2⟩
      have hb_iso : ∀ j ∈ I₁, hypercubeIsoperimBound (n - 1) (min (b j) (n - 1)) ≤ s j + b j :=
        fun j hj ↦ by
          obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hj).2
          have hw' := Finset.mem_filter.1 hw
          exact isoperim_cluster_bound hn true j hpart hTU hTV hUV hnoedge
            ⟨w, (Set.Finite.mem_toFinset _).1 hw'.1, hw'.2⟩
      have hIne : I₀.Nonempty ∨ I₁.Nonempty := by
        by_contra hboth
        rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hboth
        rw [hboth.1, hboth.2, Finset.sum_empty, Finset.sum_empty, add_zero] at hU_sum; omega
      have hbound := acl_four_cases hn hk1 hkn hIne a t b s ha_pos hb_pos ht_broken hs_broken
        ha_iso hb_iso (hU_sum ▸ hk_le_U) hT_lower
      rw [hypercubeIsoperimBound_def] at hbound
      have hm : n - 1 + 1 = n := by omega
      rw [hm] at hbound
      omega

end AngjeliChengLiptak

/-! ### 3. Component Connectivity Upper Bounds and Sharpness -/

section StarCuts

/-- Upper bound on the `(r + 1)`-component connectivity of `dualCubeGraph n` for `2 ≤ n` and
`1 ≤ r ≤ n - 1`: `cκ_{r+1}(D_n) ≤ r * n - r * (r + 1) / 2 + 1`. -/
theorem componentConnectivity_le_dualCubeGraph {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r)
    (hrn : r ≤ n - 1) :
    (dualCubeGraph n).componentConnectivity (r + 1) ≤ (r * n - r * (r + 1) / 2 + 1 : ℕ) := by
  classical
  have hcard_fin : r ≤ (Finset.univ : Finset (Fin (n - 1))).card := by
    simpa [Fintype.card_fin] using hrn
  obtain ⟨I, -, hI⟩ := (Finset.univ : Finset (Fin (n - 1))).exists_subset_card_eq hcard_fin
  let x₀ : Fin (n - 1) → Bool := fun _ ↦ false
  let y₀ : Fin (n - 1) → Bool := fun _ ↦ false
  let A := dualCubeStarLeaves (n := n) x₀ y₀ I
  let S := (dualCubeGraph n).externalNeighborSet A
  have hS_ncard : S.ncard = r * n - r * (r + 1) / 2 + 1 := by
    dsimp only [S, A]; rw [← hI]
    exact ncard_externalNeighborSet_dualCubeStarLeaves hn x₀ y₀ (hI ▸ hr1)
  have hS_encard : S.encard = ((r * n - r * (r + 1) / 2 + 1 : ℕ) : ℕ∞) := by
    rw [← (Set.toFinite S).cast_ncard_eq, hS_ncard]
  rw [← hS_encard]
  refine componentConnectivity_le_of_isComponentCut ?_
  let w₀ : DualCubeVertex n := (x₀, y₀, true)
  have hw₀_notA : w₀ ∉ A := by
    rw [mem_dualCubeStarLeaves]
    rintro ⟨i, _, heq⟩
    have hb := congrArg (fun w : DualCubeVertex n ↦ w.2.2) heq; simp [w₀] at hb
  have hw₀_notS : w₀ ∉ S := by
    dsimp only [S]
    rw [dualCubeStarLeaves_externalNeighborSet_eq x₀ y₀ (Finset.card_pos.1 (hI ▸ hr1))]
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_powersetCard, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rintro (((heq | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨i, _, heq⟩)
    · have hb := congrArg (fun w : DualCubeVertex n ↦ w.2.2) heq; simp [w₀] at hb
    · have hb := congrArg (fun w : DualCubeVertex n ↦ w.2.2) heq; simp [w₀] at hb
    · have hb := congrArg (fun w : DualCubeVertex n ↦ w.2.2) heq; simp [w₀] at hb
    · have h1 := congrFun (congrArg Prod.fst heq) i
      simp [w₀, dualCubeFlipSet_def, x₀] at h1
  have hA_sub : A ⊆ Sᶜ := fun a ha hS ↦
    Set.disjoint_left.1 (disjoint_externalNeighborSet (dualCubeGraph n) A) ha hS
  have hiso (a : DualCubeVertex n) (ha : a ∈ A) (b : ↥Sᶜ)
      (hreach : ((dualCubeGraph n).induce Sᶜ).Reachable ⟨a, hA_sub ha⟩ b) :
      b.val = a := by
    have hstep : ∀ x : ↥Sᶜ, x.val ∈ A →
        ∀ y : ↥Sᶜ, ((dualCubeGraph n).induce Sᶜ).Adj x y → False := by
      intro x hxA y hxy
      by_cases hyA : y.val ∈ A
      · exact isIndepSet_dualCubeStarLeaves x₀ y₀ I hxA hyA
          (fun h ↦ (dualCubeGraph n).ne_of_adj hxy h) hxy
      · exact y.property
          ((mem_externalNeighborSet_iff (dualCubeGraph n)).2 ⟨hyA, x.val, hxA, hxy⟩)
    obtain ⟨w⟩ := hreach
    cases w with
    | nil => rfl
    | @cons _ v _ hadj _ => exact (hstep ⟨a, hA_sub ha⟩ ha v hadj).elim
  let e : Fin r ≃ ↥(I : Set (Fin (n - 1))) := (I.equivFinOfCardEq hI).symm
  let pt (j : Fin r) : DualCubeVertex n :=
    (Function.update x₀ (e j).val (!x₀ (e j).val), y₀, false)
  have hpt_mem (j : Fin r) : pt j ∈ A :=
    mem_dualCubeStarLeaves.2 ⟨(e j).val, (e j).property, rfl⟩
  have hpt_inj : Function.Injective pt := fun j₁ j₂ h ↦ by
    apply e.injective; apply Subtype.ext
    by_contra hne
    have h1 := congrFun (congrArg Prod.fst h) (e j₁).val
    simp [pt, Function.update_of_ne hne] at h1
  let ψ : Fin (r + 1) → ((dualCubeGraph n).induce Sᶜ).ConnectedComponent :=
    Fin.cases (((dualCubeGraph n).induce Sᶜ).connectedComponentMk ⟨w₀, hw₀_notS⟩)
      (fun j ↦ ((dualCubeGraph n).induce Sᶜ).connectedComponentMk ⟨pt j, hA_sub (hpt_mem j)⟩)
  have hψ_inj : Function.Injective ψ := by
    refine Fin.cases ?_ ?_
    · refine Fin.cases (fun _ ↦ rfl) fun j h ↦ ?_
      have hw : w₀ = pt j := hiso (pt j) (hpt_mem j) ⟨w₀, hw₀_notS⟩ (ConnectedComponent.eq.1 h.symm)
      exact (hw₀_notA (hw ▸ hpt_mem j)).elim
    · intro j₁
      refine Fin.cases (fun h ↦ ?_) (fun j₂ h ↦ ?_)
      · have hw : w₀ = pt j₁ :=
          hiso (pt j₁) (hpt_mem j₁) ⟨w₀, hw₀_notS⟩ (ConnectedComponent.eq.1 h)
        exact (hw₀_notA (hw ▸ hpt_mem j₁)).elim
      · have ha := hiso (pt j₁) (hpt_mem j₁) ⟨pt j₂, hA_sub (hpt_mem j₂)⟩
          (ConnectedComponent.eq.1 h)
        exact congrArg Fin.succ (hpt_inj ha.symm)
  have hcard := ENat.card_le_card_of_injective hψ_inj
  simpa using hcard

/-- Exact `k`-vertex star component whose external neighborhood has cardinality
`k * n - k * (k + 1) / 2 + 1`, demonstrating sharpness of the Angjeli--Cheng--Liptak bound
for every `2 ≤ n` and `1 ≤ k ≤ n - 1`. -/
theorem exists_card_dualCubeGraph_component_eq {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (x₀ y₀ : Fin (n - 1) → Bool) {I' : Finset (Fin (n - 1))}
    (hI' : I'.card = k - 1) :
    let K : Set (DualCubeVertex n) := insert (x₀, y₀, false) (dualCubeStarLeaves x₀ y₀ I')
    let T : Set (DualCubeVertex n) := (dualCubeGraph n).externalNeighborSet K
    K.ncard = k ∧ T.ncard = k * n - k * (k + 1) / 2 + 1 ∧
      ∃ C : ((dualCubeGraph n).induce Tᶜ).ConnectedComponent,
        {v : ↥Tᶜ | ((dualCubeGraph n).induce Tᶜ).connectedComponentMk v = C}.ncard = k ∧
        k ≤ {v : ↥Tᶜ | ((dualCubeGraph n).induce Tᶜ).connectedComponentMk v ≠ C}.ncard := by
  classical
  dsimp only
  let v₀ : DualCubeVertex n := (x₀, y₀, false)
  let A : Set (DualCubeVertex n) := dualCubeStarLeaves x₀ y₀ I'
  let K : Set (DualCubeVertex n) := insert v₀ A
  let T : Set (DualCubeVertex n) := (dualCubeGraph n).externalNeighborSet K
  have hv₀_notA : v₀ ∉ A := by
    rw [mem_dualCubeStarLeaves]
    rintro ⟨i, _, heq⟩
    have h1 := congrFun (congrArg Prod.fst heq) i; simp [v₀] at h1
  have hK_ncard : K.ncard = k := by
    rw [Set.ncard_insert_of_notMem hv₀_notA (Set.toFinite A), ncard_dualCubeStarLeaves, hI']
    omega
  have hT_ncard : T.ncard = k * n - k * (k + 1) / 2 + 1 := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hI'_emp : I' = ∅ := Finset.card_eq_zero.1 (by simpa using hI')
      have hA_emp : A = ∅ := by subst hI'_emp; simp [A, dualCubeStarLeaves_def]
      have hT_nb : T = (dualCubeGraph n).neighborSet v₀ := by
        ext w; dsimp only [T, K]
        rw [mem_externalNeighborSet_iff, mem_neighborSet, hA_emp]
        simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false]
        exact ⟨by rintro ⟨_, u, rfl, hadj⟩; exact hadj,
          fun hadj ↦ ⟨fun h ↦ (dualCubeGraph n).loopless.irrefl _ (h ▸ hadj), v₀, rfl, hadj⟩⟩
      rw [hT_nb, ← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree,
        degree_dualCubeGraph (by omega)]
      omega
    · have hI'_pos : 1 ≤ I'.card := by omega
      have hT_eq : T = (dualCubeGraph n).externalNeighborSet A \ {v₀} ∪
          ((dualCubeGraph n).neighborSet v₀ \ K) := by
        ext w
        simp only [T, K, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          mem_externalNeighborSet_iff, Set.mem_insert_iff, mem_neighborSet]
        constructor
        · rintro ⟨hwK, u, hu, hadj⟩
          rcases hu with rfl | huA
          · exact Or.inr ⟨hadj, hwK⟩
          · exact Or.inl ⟨⟨fun h ↦ hwK (Or.inr h), u, huA, hadj⟩, fun h ↦ hwK (Or.inl h)⟩
        · rintro (⟨⟨hwA, u, huA, hadj⟩, hw0⟩ | ⟨hadj, hwK⟩)
          · exact ⟨fun h ↦ h.elim hw0 hwA, u, Or.inr huA, hadj⟩
          · exact ⟨hwK, v₀, Or.inl rfl, hadj⟩
      have hdisj : Disjoint ((dualCubeGraph n).externalNeighborSet A \ {v₀})
          ((dualCubeGraph n).neighborSet v₀ \ K) := by
        rw [Set.disjoint_left]
        intro w ⟨hwA', hw0⟩ ⟨hadj0, _⟩
        rw [dualCubeStarLeaves_externalNeighborSet_eq x₀ y₀ (Finset.card_pos.1 hI'_pos)] at hwA'
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_powersetCard, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and] at hwA'
        rcases hwA' with ((hw0' | ⟨P, ⟨_, hPcard⟩, rfl⟩) | ⟨⟨i, j⟩, ⟨hiI, hjI⟩, rfl⟩) | ⟨i, _, rfl⟩
        · exact hw0 hw0'
        · rw [mem_neighborSet, dualCubeGraph_adj] at hadj0
          rcases hadj0 with ⟨_, _, _, hadj⟩ | ⟨hu, _, _⟩ | ⟨hb, _, _⟩
          · rw [hypercubeGraph_adj] at hadj; obtain ⟨l, _, huniq⟩ := hadj
            obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hPcard
            have hi' : x₀ i ≠ dualCubeFlipSet x₀ {i, j} i := by simp [dualCubeFlipSet_def]
            have hj' : x₀ j ≠ dualCubeFlipSet x₀ {i, j} j := by simp [dualCubeFlipSet_def]
            have hiw : i = l := by_contra fun h ↦ hi' (huniq i h)
            have hjw : j = l := by_contra fun h ↦ hj' (huniq j h)
            exact hij (hiw.trans hjw.symm)
          · simp [v₀] at hu
          · exact hb rfl
        · have hij' : i ≠ j := fun h ↦ hjI (h ▸ hiI)
          rw [mem_neighborSet, dualCubeGraph_adj] at hadj0
          rcases hadj0 with ⟨_, _, _, hadj⟩ | ⟨hu, _, _⟩ | ⟨hb, _, _⟩
          · rw [hypercubeGraph_adj] at hadj; obtain ⟨l, _, huniq⟩ := hadj
            have hi' : x₀ i ≠ dualCubeFlipSet x₀ {i, j} i := by simp [dualCubeFlipSet_def]
            have hj' : x₀ j ≠ dualCubeFlipSet x₀ {i, j} j := by simp [dualCubeFlipSet_def]
            have hiw : i = l := by_contra fun h ↦ hi' (huniq i h)
            have hjw : j = l := by_contra fun h ↦ hj' (huniq j h)
            exact hij' (hiw.trans hjw.symm)
          · simp [v₀] at hu
          · exact hb rfl
        · rw [mem_neighborSet, dualCubeGraph_adj] at hadj0
          rcases hadj0 with ⟨_, hv22, _, _⟩ | ⟨hu, _, _⟩ | ⟨_, hx, _⟩
          · simp at hv22
          · simp [v₀] at hu
          · have hi := congrFun hx i; simp [v₀, dualCubeFlipSet_def] at hi
      have hv0_mem_ext : v₀ ∈ (dualCubeGraph n).externalNeighborSet A := by
        rw [dualCubeStarLeaves_externalNeighborSet_eq x₀ y₀ (Finset.card_pos.1 hI'_pos)]; simp [v₀]
      have h1 : ((dualCubeGraph n).externalNeighborSet A \ {v₀}).ncard =
          (k - 1) * n - (k - 1) * k / 2 := by
        rw [Set.ncard_sdiff_singleton_of_mem hv0_mem_ext,
          ncard_externalNeighborSet_dualCubeStarLeaves hn x₀ y₀ hI'_pos, hI']
        have hkm : k - 1 + 1 = k := by omega
        rw [hkm, Nat.add_sub_cancel]
      have h2 : ((dualCubeGraph n).neighborSet v₀ \ K).ncard = n - k + 1 := by
        have hsub : (dualCubeGraph n).neighborSet v₀ ∩ K = A := by
          ext w; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff, K]
          constructor
          · rintro ⟨hadj, rfl | hwA⟩
            · exact ((dualCubeGraph n).loopless.irrefl _ hadj).elim
            · exact hwA
          · intro hwA; refine ⟨?_, Or.inr hwA⟩
            rw [mem_dualCubeStarLeaves] at hwA; obtain ⟨i, _, rfl⟩ := hwA
            rw [dualCubeGraph_adj]
            exact Or.inl ⟨rfl, rfl, rfl, hypercubeGraph_adj_iff_exists_update_not.2 ⟨i, rfl⟩⟩
        have hK_inter_ncard : ((dualCubeGraph n).neighborSet v₀ ∩ K).ncard = k - 1 := by
          rw [hsub, ncard_dualCubeStarLeaves, hI']
        have hnb_ncard : ((dualCubeGraph n).neighborSet v₀).ncard = n := by
          rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree,
            degree_dualCubeGraph (by omega)]
        have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard ((dualCubeGraph n).neighborSet v₀) K
          (Set.toFinite _)
        rw [hK_inter_ncard, hnb_ncard] at hsplit; omega
      rw [hT_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), h1, h2]
      obtain ⟨q₁, hq₁⟩ := two_dvd_pred_mul k
      obtain ⟨q₂, hq₂⟩ := two_dvd_mul_succ k
      rw [hq₁, Nat.mul_div_cancel_left _ (by decide), hq₂, Nat.mul_div_cancel_left _ (by decide)]
      have hq₁le : q₁ ≤ (k - 1) * n := by
        have : (k - 1) * k ≤ (k - 1) * (2 * n) := Nat.mul_le_mul_left _ (by omega)
        rw [hq₁] at this; linarith
      have hq₂le : q₂ ≤ k * n := by
        have : k * (k + 1) ≤ k * (2 * n) := Nat.mul_le_mul_left k (by omega)
        rw [hq₂] at this; linarith
      have hk_le_n : k ≤ n := by omega
      zify [hk1, hk_le_n, hq₁le, hq₂le] at hq₁ hq₂ ⊢; linarith
  have hv0_notT : v₀ ∉ T := fun h ↦ Set.disjoint_left.1
    (disjoint_externalNeighborSet (dualCubeGraph n) K) (Set.mem_insert v₀ A) h
  let G := (dualCubeGraph n).induce Tᶜ
  let C : G.ConnectedComponent := G.connectedComponentMk ⟨v₀, hv0_notT⟩
  have hcomp_eq : {v : ↥Tᶜ | G.connectedComponentMk v = C} = {v : ↥Tᶜ | v.val ∈ K} := by
    ext v; simp only [Set.mem_ofPred_eq, C]
    constructor
    · intro h
      have hstep : ∀ x y : ↥Tᶜ, G.Adj x y → (x.val ∈ K ↔ y.val ∈ K) := fun x y hxy ↦
        ⟨fun hxK ↦ by_contra fun hyK ↦ y.property
          ((mem_externalNeighborSet_iff (dualCubeGraph n)).2 ⟨hyK, x.val, hxK, hxy⟩),
         fun hyK ↦ by_contra fun hxK ↦ x.property
          ((mem_externalNeighborSet_iff (dualCubeGraph n)).2 ⟨hxK, y.val, hyK, hxy.symm⟩)⟩
      have hwalk : ∀ {a b : ↥Tᶜ}, G.Walk a b → (a.val ∈ K ↔ b.val ∈ K) := by
        intro a b w; induction w with
        | nil => rfl
        | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
      obtain ⟨w⟩ := ConnectedComponent.eq.1 h
      exact (hwalk w).2 (Set.mem_insert v₀ A)
    · rintro (hv0 | hvA)
      · exact congrArg G.connectedComponentMk (Subtype.ext hv0)
      · rw [mem_dualCubeStarLeaves] at hvA; obtain ⟨i, _, hveq⟩ := hvA
        have hadj : G.Adj v ⟨v₀, hv0_notT⟩ := by
          change (dualCubeGraph n).Adj v.val v₀
          rw [hveq, dualCubeGraph_adj]
          exact Or.inl ⟨rfl, rfl, rfl, (hypercubeGraph_adj_iff_exists_update_not.2 ⟨i, rfl⟩).symm⟩
        exact ConnectedComponent.eq.2 hadj.reachable
  have hC_ncard : {v : ↥Tᶜ | G.connectedComponentMk v = C}.ncard = k := by
    rw [hcomp_eq]
    have himg : Subtype.val '' {v : ↥Tᶜ | v.val ∈ K} = K := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨by rintro ⟨a, _, haK, rfl⟩; exact haK, fun hxK ↦
        ⟨x, fun hxT ↦ Set.disjoint_left.1
          (disjoint_externalNeighborSet (dualCubeGraph n) K) hxK hxT, hxK, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hK_ncard]
  have hKT_snd : ∀ v ∈ K ∪ T, v.2.1 = y₀ := by
    rintro v (hvK | hvT)
    · rcases hvK with rfl | hvA
      · rfl
      · rw [mem_dualCubeStarLeaves] at hvA; obtain ⟨_, _, rfl⟩ := hvA; rfl
    · rw [mem_externalNeighborSet_iff] at hvT; obtain ⟨_, u, huK, hadj⟩ := hvT
      have hu21 : u.2.1 = y₀ := by
        rcases huK with rfl | huA
        · rfl
        · rw [mem_dualCubeStarLeaves] at huA; obtain ⟨_, _, rfl⟩ := huA; rfl
      have hu22 : u.2.2 = false := by
        rcases huK with rfl | huA
        · rfl
        · rw [mem_dualCubeStarLeaves] at huA; obtain ⟨_, _, rfl⟩ := huA; rfl
      rw [dualCubeGraph_adj] at hadj
      rcases hadj with ⟨_, _, heq, _⟩ | ⟨hu, _, _⟩ | ⟨_, _, heq⟩
      · exact heq.symm.trans hu21
      · exact absurd (hu22.symm.trans hu) Bool.false_ne_true
      · exact heq.symm.trans hu21
  have hC_compl : k ≤ {v : ↥Tᶜ | G.connectedComponentMk v ≠ C}.ncard := by
    let y₁ : Fin (n - 1) → Bool := fun i ↦ !y₀ i
    have hy₁_ne : y₁ ≠ y₀ := fun h ↦ Bool.not_ne_self _ (congrFun h ⟨0, by omega⟩)
    let D := dualCubeCluster n false y₁
    have hD_sub : D ⊆ (K ∪ T)ᶜ := fun w hwD hwKT ↦
      hy₁_ne ((mem_dualCubeCluster_false.1 hwD).2.symm.trans (hKT_snd w hwKT))
    have hD_lift : D ⊆ Subtype.val '' {v : ↥Tᶜ | G.connectedComponentMk v ≠ C} := fun w hwD ↦ by
      have hwKT := hD_sub hwD; have hwT : w ∈ Tᶜ := fun h ↦ hwKT (Or.inr h)
      refine ⟨⟨w, hwT⟩, ?_, rfl⟩
      intro hmk; have hmem : (⟨w, hwT⟩ : ↥Tᶜ) ∈ {v : ↥Tᶜ | G.connectedComponentMk v = C} := hmk
      rw [hcomp_eq] at hmem; exact hwKT (Or.inl hmem)
    have hk_pow : k ≤ D.ncard := by
      rw [ncard_dualCubeCluster]; exact hkn.trans (Nat.lt_two_pow_self (n := n - 1)).le
    have himg_le := Set.ncard_le_ncard hD_lift (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at himg_le
    exact hk_pow.trans himg_le
  exact ⟨hK_ncard, hT_ncard, C, hC_ncard, hC_compl⟩

end StarCuts

/-! ### 4. Concrete Witnesses on `D_2`, `D_3`, and `D_4` -/

section Witnesses

private lemma cycleGraph_eight_compl_singleton_preconnected (a : Fin 8) :
    ((cycleGraph 8).induce ({a} : Set (Fin 8))ᶜ).Preconnected := by
  have ha1 : a + 1 ∉ ({a} : Set (Fin 8)) := by
    simp only [Set.mem_singleton_iff]; intro h; have h1 := sub_eq_zero.2 h; simp at h1
  have hstep : ∀ (j : ℕ) (hj7 : j < 7)
      (hj : a + ⟨j + 1, by omega⟩ ∉ ({a} : Set (Fin 8))),
      ((cycleGraph 8).induce ({a} : Set (Fin 8))ᶜ).Reachable
        ⟨a + 1, ha1⟩ ⟨a + ⟨j + 1, by omega⟩, hj⟩ := by
    intro j hj7
    induction j with
    | zero => intro _; exact .rfl
    | succ j ih =>
      intro hj'
      have hj_prev : a + ⟨j + 1, by omega⟩ ∉ ({a} : Set (Fin 8)) := by
        simp only [Set.mem_singleton_iff]; intro h
        have h' : (⟨j + 1, by omega⟩ : Fin 8) = 0 :=
          add_left_cancel (show a + ⟨j + 1, by omega⟩ = a + 0 by simp [h])
        have hval := congrArg Fin.val h'; simp at hval
      have hadj : ((cycleGraph 8).induce ({a} : Set (Fin 8))ᶜ).Adj
          ⟨a + ⟨j + 1, by omega⟩, hj_prev⟩ ⟨a + ⟨j + 1 + 1, by omega⟩, hj'⟩ := by
        change (cycleGraph 8).Adj (a + ⟨j + 1, by omega⟩) (a + ⟨j + 1 + 1, by omega⟩)
        rw [cycleGraph_adj]; right
        let x : Fin 8 := ⟨j + 1, by omega⟩
        have hinc : (⟨j + 1 + 1, by omega⟩ : Fin 8) = x + 1 :=
          Fin.ext (by dsimp [x]; simp only [Fin.val_add, Fin.val_one]; omega)
        have hsub : (a + (x + 1)) - (a + x) = 1 := by
          rw [sub_eq_iff_eq_add, add_comm 1, add_assoc]
        change (a + (⟨j + 1 + 1, by omega⟩ : Fin 8)) - (a + x) = 1
        rw [hinc, hsub]
      exact (ih (by omega) hj_prev).trans hadj.reachable
  have hroot : ∀ x : ↥({a} : Set (Fin 8))ᶜ,
      ((cycleGraph 8).induce ({a} : Set (Fin 8))ᶜ).Reachable ⟨a + 1, ha1⟩ x := by
    rintro ⟨x, hx⟩
    let d : Fin 8 := x - a
    have hd0 : d.val ≠ 0 := fun h0 ↦ hx (sub_eq_zero.1 (Fin.ext h0))
    have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero hd0
    have hd7 : d.val - 1 < 7 := by omega
    have hxeq : a + ⟨(d.val - 1) + 1, by omega⟩ = x := by
      have : (⟨(d.val - 1) + 1, by omega⟩ : Fin 8) = d := Fin.ext (by dsimp only; omega)
      rw [this]; simp [d]
    have h1 := hstep (d.val - 1) hd7 (hxeq.symm ▸ hx)
    have hsub : (⟨a + ⟨(d.val - 1) + 1, by omega⟩, hxeq.symm ▸ hx⟩ : ↥({a} : Set (Fin 8))ᶜ) =
        ⟨x, hx⟩ := Subtype.ext hxeq
    exact hsub ▸ h1
  intro u v
  exact (hroot u).symm.trans (hroot v)

/-- The 2-component connectivity of `dualCubeGraph 2` ($D_2 \simeq_g C_8$) is exactly `2`. -/
theorem componentConnectivity_dualCubeGraph_two_two :
    (dualCubeGraph 2).componentConnectivity 2 = 2 := by
  have hle : (dualCubeGraph 2).componentConnectivity 2 ≤ 2 := by
    simpa using componentConnectivity_le_dualCubeGraph (n := 2) (r := 1) le_rfl le_rfl le_rfl
  have hiso : (dualCubeGraph 2).componentConnectivity 2 = (cycleGraph 8).componentConnectivity 2 :=
    (dualCubeTwoIsoCycleGraphEight.componentConnectivity_eq 2).symm
  have hne : cycleGraph 8 ≠ ⊤ := by simp [cycleGraph_eq_top_iff]
  have hvc : (cycleGraph 8).IsVertexConnected 2 := by
    rw [isVertexConnected_iff]
    refine ⟨by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, fun s hs ↦ ?_⟩
    have hs_fin : s.Finite := Set.toFinite s
    have hcard : hs_fin.toFinset.card < 2 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have := (hs_fin.cast_ncard_eq).symm ▸ hs
      exact_mod_cast this
    by_cases hs0 : hs_fin.toFinset.card = 0
    · have hsemp : s = ∅ := by
        rw [← Set.Finite.coe_toFinset hs_fin, Finset.card_eq_zero.1 hs0, Finset.coe_empty]
      subst hsemp
      have hconn8 : (cycleGraph 8).Connected :=
        dualCubeTwoIsoCycleGraphEight.connected_iff.1 (connected_dualCubeGraph 2)
      let e : (cycleGraph 8).induce (∅ : Set (Fin 8))ᶜ ≃g cycleGraph 8 :=
        { toFun := fun x ↦ x.val
          invFun := fun x ↦ ⟨x, fun h ↦ h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact (e.connected_iff.2 hconn8).preconnected
    · have hcard1 : hs_fin.toFinset.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard1
      have hsa : s = {a} := by
        rw [← Set.Finite.coe_toFinset hs_fin, ha, Finset.coe_singleton]
      subst hsa
      exact cycleGraph_eight_compl_singleton_preconnected a
  have hge : (2 : ℕ∞) ≤ (dualCubeGraph 2).componentConnectivity 2 := by
    rw [hiso, componentConnectivity_two_eq_vertexConnectivity_of_ne_top hne]
    exact (isVertexConnected_iff_le_vertexConnectivity 2).1 hvc
  exact le_antisymm hle hge

/-- Concrete structural witness on `D_2`: `8` vertices, `2`-regular, bipartite, connected,
non-complete, and `componentConnectivity (dualCubeGraph 2) 2 = 2`. -/
theorem dualCubeGraph_two_witness :
    Fintype.card (DualCubeVertex 2) = 8 ∧
    (dualCubeGraph 2).IsRegularOfDegree 2 ∧
    (dualCubeGraph 2).IsBipartite ∧
    (dualCubeGraph 2).Connected ∧
    dualCubeGraph 2 ≠ ⊤ ∧
    (dualCubeGraph 2).componentConnectivity 2 = 2 :=
  ⟨by simp, isRegularOfDegree_dualCubeGraph (by decide), isBipartite_dualCubeGraph 2,
    connected_dualCubeGraph 2, dualCubeGraph_ne_top (by decide),
    componentConnectivity_dualCubeGraph_two_two⟩

/-- Concrete witness on `D_3`: `32` vertices, `3`-regular, `cκ_3(D_3) ≤ 4`, a `3`-deletion ACL
witness with a `1`-vertex isolated component and a `28`-vertex giant component, and a `4`-deletion
sharpness witness with a `2`-vertex component and at least `2` vertices outside. -/
theorem dualCubeGraph_three_acl_witness :
    Fintype.card (DualCubeVertex 3) = 32 ∧
    (dualCubeGraph 3).IsRegularOfDegree 3 ∧
    (dualCubeGraph 3).componentConnectivity 3 ≤ 4 ∧
    (let v₀ : DualCubeVertex 3 := (fun _ ↦ false, fun _ ↦ false, false)
     let T₃ : Set (DualCubeVertex 3) := (dualCubeGraph 3).neighborSet v₀
     T₃.ncard = 3 ∧
     ∃ C : ((dualCubeGraph 3).induce T₃ᶜ).ConnectedComponent,
       ({v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v ≠ C}).ncard = 1 ∧
       ({v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v = C}).ncard = 28) ∧
    (let x₀ : Fin 2 → Bool := fun _ ↦ false
     let y₀ : Fin 2 → Bool := fun _ ↦ false
     let K : Set (DualCubeVertex 3) := insert (x₀, y₀, false) (dualCubeStarLeaves x₀ y₀ {0})
     let T₄ : Set (DualCubeVertex 3) := (dualCubeGraph 3).externalNeighborSet K
     T₄.ncard = 4 ∧ K.ncard = 2 ∧
     ∃ C : ((dualCubeGraph 3).induce T₄ᶜ).ConnectedComponent,
       {v : ↥T₄ᶜ | ((dualCubeGraph 3).induce T₄ᶜ).connectedComponentMk v = C}.ncard = 2 ∧
       2 ≤ {v : ↥T₄ᶜ | ((dualCubeGraph 3).induce T₄ᶜ).connectedComponentMk v ≠ C}.ncard) := by
  refine ⟨by simp, isRegularOfDegree_dualCubeGraph (by decide), ?_, ?_, ?_⟩
  · simpa using componentConnectivity_le_dualCubeGraph (n := 3) (r := 2) (by decide) (by decide)
      (by decide)
  · dsimp only
    let v₀ : DualCubeVertex 3 := (fun _ ↦ false, fun _ ↦ false, false)
    let T₃ : Set (DualCubeVertex 3) := (dualCubeGraph 3).neighborSet v₀
    have hT₃_card : T₃.ncard = 3 := by
      dsimp only [T₃]
      rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree,
        degree_dualCubeGraph (by decide)]
    have hv₀_notT : v₀ ∉ T₃ := (dualCubeGraph 3).loopless.irrefl v₀
    have hv₀_isolated : ∀ x : ↥T₃ᶜ,
        ((dualCubeGraph 3).induce T₃ᶜ).Reachable ⟨v₀, hv₀_notT⟩ x → x.val = v₀ := by
      intro x hx
      have hwalk : ∀ a b : ↥T₃ᶜ, ((dualCubeGraph 3).induce T₃ᶜ).Walk a b →
          a.val = v₀ → b.val = v₀ := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons a b c hadj _ _ =>
          intro ha
          exact (b.property ((mem_neighborSet (dualCubeGraph 3) v₀ b.val).2
            (ha ▸ (hadj : (dualCubeGraph 3).Adj a.val b.val)))).elim
      obtain ⟨w⟩ := hx
      exact hwalk ⟨v₀, hv₀_notT⟩ x w rfl
    have hdisconn : ¬ ((dualCubeGraph 3).induce T₃ᶜ).Connected := by
      intro hconn
      let w₀ : DualCubeVertex 3 := (fun _ ↦ true, fun _ ↦ true, false)
      have hw₀_notT : w₀ ∉ T₃ := by
        rw [mem_neighborSet, dualCubeGraph_adj]
        rintro (⟨_, _, hy, _⟩ | ⟨hu, _, _⟩ | ⟨hb, _, _⟩)
        · have h0 := congrFun hy 0; simp [v₀, w₀] at h0
        · simp [v₀] at hu
        · exact hb rfl
      have hw₀_eq := hv₀_isolated ⟨w₀, hw₀_notT⟩ (hconn ⟨v₀, hv₀_notT⟩ ⟨w₀, hw₀_notT⟩)
      have h0 := congrFun (congrArg Prod.fst hw₀_eq) 0; simp [v₀, w₀] at h0
    rcases dualCubeGraph_angjeli_cheng_liptak (n := 3) (k := 2) (by decide) (by decide) (by decide)
        (by rw [hT₃_card]) with hconn | ⟨C, hne_le, _⟩
    · exact (hdisconn hconn).elim
    · have hv₀_neC : ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk ⟨v₀, hv₀_notT⟩ ≠ C := by
        intro heq
        have hsub : {v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v = C} ⊆
            {⟨v₀, hv₀_notT⟩} := fun x hx ↦
          Subtype.ext (hv₀_isolated x (ConnectedComponent.eq.1 (hx.trans heq.symm)).symm)
        have hle1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton _).le
        omega
      have hne_ge1 : 1 ≤
          ({v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v ≠ C}).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨⟨v₀, hv₀_notT⟩, hv₀_neC⟩
      have hne_eq1 :
          ({v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v ≠ C}).ncard = 1 := by
        omega
      have hsum : ({v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v = C}).ncard +
          ({v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v ≠ C}).ncard =
          Nat.card ↥T₃ᶜ := by
        rw [← Nat.card_coe_set_eq]
        have heq := Set.ncard_add_ncard_compl
          {v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v = C}
        rw [Nat.card_coe_set_eq]
        simpa [Set.compl_ofPred] using heq
      have hcard_Tc : Nat.card ↥T₃ᶜ = 29 := by
        rw [Nat.card_coe_set_eq]
        have hcomp := Set.ncard_add_ncard_compl T₃
        rw [Nat.card_eq_fintype_card, card_dualCubeVertex (by decide), hT₃_card] at hcomp
        omega
      rw [hcard_Tc, hne_eq1] at hsum
      have hC_card :
          ({v : ↥T₃ᶜ | ((dualCubeGraph 3).induce T₃ᶜ).connectedComponentMk v = C}).ncard =
          28 := by
        omega
      exact ⟨hT₃_card, C, by dsimp only [T₃, v₀] at hne_eq1 ⊢; exact hne_eq1,
        by dsimp only [T₃, v₀] at hC_card ⊢; exact hC_card⟩
  · dsimp only
    have hex := exists_card_dualCubeGraph_component_eq (n := 3) (k := 2) (by decide) (by decide)
      (by decide) (fun _ ↦ false) (fun _ ↦ false) (I' := {0}) (by decide)
    exact ⟨hex.2.1, hex.1, hex.2.2⟩

/-- Concrete witness on `D_4`: `128` vertices, `4`-regular,
`componentConnectivity (dualCubeGraph 4) 3 ≤ 6`, `componentConnectivity (dualCubeGraph 4) 4 ≤ 7`,
and Angjeli--Cheng--Liptak bound `T.ncard ≤ 6` at `k = 3`. -/
theorem dualCubeGraph_four_witness :
    Fintype.card (DualCubeVertex 4) = 128 ∧
    (dualCubeGraph 4).IsRegularOfDegree 4 ∧
    (dualCubeGraph 4).componentConnectivity 3 ≤ 6 ∧
    (dualCubeGraph 4).componentConnectivity 4 ≤ 7 ∧
    ∀ T : Set (DualCubeVertex 4), T.ncard ≤ 6 →
      ((dualCubeGraph 4).induce Tᶜ).Connected ∨
        ∃ C : ((dualCubeGraph 4).induce Tᶜ).ConnectedComponent,
          ({v : ↥Tᶜ | ((dualCubeGraph 4).induce Tᶜ).connectedComponentMk v ≠ C}).ncard ≤ 2 ∧
          3 ≤ ({v : ↥Tᶜ | ((dualCubeGraph 4).induce Tᶜ).connectedComponentMk v = C}).ncard := by
  refine ⟨by simp, isRegularOfDegree_dualCubeGraph (by decide), ?_, ?_, ?_⟩
  · simpa using componentConnectivity_le_dualCubeGraph (n := 4) (r := 2) (by decide) (by decide)
      (by decide)
  · simpa using componentConnectivity_le_dualCubeGraph (n := 4) (r := 3) (by decide) (by decide)
      (by decide)
  · intro T hT
    exact dualCubeGraph_angjeli_cheng_liptak (n := 4) (k := 3) (by decide) (by decide) (by decide)
      (by simpa using hT)

end Witnesses

end SimpleGraph
