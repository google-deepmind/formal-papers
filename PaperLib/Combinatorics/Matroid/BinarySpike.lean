/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.KinserInequality
public import PaperLib.Combinatorics.MatroidRelaxation.Basic

/-!
# Binary Spikes, Circuit–Hyperplanes, Self-Duality, and Ingleton Failures

Constructs the rank-`r` binary spike `Matroid.binarySpike r` on `Fin r ⊕ Fin r` over `ZMod 2`,
proves its rank, simplicity, and self-duality, classifies its circuits and circuit–hyperplanes
(counting the `2 ^ (r - 1)` transversal ones), and shows that relaxing any circuit–hyperplane
for even `r ≥ 4` violates Ingleton (`Matroid.even_binarySpike_relax_not_satisfiesIngleton`).

## Main declarations

- **Basic & duality**: `binarySpikeVec`, `binarySpike`, `binarySpike_isBinary`, `binarySpike_rank`,
  `binarySpike_simple`, `binarySpike_dual_eq_mapEquiv`, `binarySpike_dual_{isIso,eq_self}`.
- **Circuits & counting**: `spikeLeg`, `IsSpikeTransversal`, `spikeTransversalEquiv`,
  `binarySpike_isCircuit_iff`, `binarySpike_isCircuitHyperplane_{iff,transversal_ncard}`.
- **Ingleton failures**: `IsCircuitHyperplane.relax_rk_{self,of_ne}`,
  `even_binarySpike_relax_not_{satisfiesIngleton,isInDualKinserClass_four}`.

## References

* Amanda Cameron, *Kinser inequalities and related matroids*, arXiv:1401.0500 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Set Function Submodule

namespace Matroid

/-! ### 1. Binary Spike Vector Representation and Basic Properties -/

section BinarySpikeConstruction

/-- Canonical `ZMod 2` vector representation of the rank-`r` binary spike on `Fin r ⊕ Fin r`. -/
def binarySpikeVec (r : ℕ) : (Fin r ⊕ Fin r) → (Fin r → ZMod 2)
  | Sum.inl i => fun j ↦ if i.val = 0 then (if j.val = 0 then 0 else 1) else (if i =
      j then 1 else 0)
  | Sum.inr i => fun j ↦ if i.val = 0 then (if j.val = 0 then 1 else 0) else (if i =
      j then 0 else 1)

/-- Definitional evaluation of `binarySpikeVec` on `Sum.inl`. -/
@[simp] theorem binarySpikeVec_inl (r : ℕ) (i j : Fin r) :
    binarySpikeVec r (Sum.inl i) j =
      if i.val = 0 then (if j.val = 0 then 0 else 1) else (if i = j then 1 else 0) := by
  rw [binarySpikeVec]

/-- Definitional evaluation of `binarySpikeVec` on `Sum.inr`. -/
@[simp] theorem binarySpikeVec_inr (r : ℕ) (i j : Fin r) :
    binarySpikeVec r (Sum.inr i) j =
      if i.val = 0 then (if j.val = 0 then 1 else 0) else (if i = j then 0 else 1) := by
  rw [binarySpikeVec]

private def legCoord {r : ℕ} : (Fin r ⊕ Fin r) → Fin r
  | Sum.inl i => i | Sum.inr i => i

private def spikeSign {r : ℕ} : (Fin r ⊕ Fin r) → ZMod 2
  | Sum.inl i => if i.val = 0 then 1 else 0 | Sum.inr i => if i.val = 0 then 0 else 1

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} : a ≠ 0 → a = 1 := by decide +revert

private lemma even_iff_zmod_two_eq_zero {n : ℕ} : Even n ↔ (n : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

private lemma binarySpikeVec_eq_single_add_sign {r : ℕ} (x : Fin r ⊕ Fin r) (j : Fin r) :
    binarySpikeVec r x j = (if legCoord x = j then 1 else 0) + spikeSign x := by
  rcases x with i | i <;>
    simp only [binarySpikeVec_inl, binarySpikeVec_inr, legCoord, spikeSign] <;>
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> by_cases hij : i = j <;>
    simp_all [Fin.ext_iff, zmod_two_one_add_one]

/-- Every spike leg `{Sum.inl i, Sum.inr i}` sums to the all-ones vector in `Fin r → ZMod 2`. -/
theorem binarySpikeVec_inl_add_inr (r : ℕ) (i : Fin r) :
    binarySpikeVec r (Sum.inl i) + binarySpikeVec r (Sum.inr i) = fun _ ↦ 1 := by
  ext j; simp only [Pi.add_apply, binarySpikeVec_inl, binarySpikeVec_inr]; split_ifs <;> rfl

private lemma sum_ite_zero_eq_one {r : ℕ} (hr : 1 ≤ r) :
    (∑ i : Fin r, if i.val = 0 then (1 : ZMod 2) else 0) = 1 := by
  have hc : ∀ i : Fin r, (if i.val = 0 then (1 : ZMod 2) else 0) =
      if i = ⟨0, hr⟩ then 1 else 0 := fun i ↦ by simp [Fin.ext_iff]
  simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The `Sum.inl` branch vectors of `binarySpikeVec r` sum to zero. -/
theorem binarySpikeVec_sum_inl_eq_zero (r : ℕ) :
    ∑ i : Fin r, binarySpikeVec r (Sum.inl i) = 0 := by
  ext j
  have h1 : (∑ i : Fin r, if legCoord (Sum.inl i) = j then (1 : ZMod 2) else 0) = 1 := by
    have hc : ∀ i : Fin r, (if legCoord (Sum.inl i) = j then (1 : ZMod 2) else 0) =
      if i = j then 1 else 0 := fun _ ↦ rfl
    simp [hc]
  simp only [Finset.sum_apply, Pi.zero_apply, binarySpikeVec_eq_single_add_sign, spikeSign,
    Finset.sum_add_distrib]
  rw [h1, sum_ite_zero_eq_one (Fin.pos j)]; rfl

private def stdSpikeElem {r : ℕ} (j : Fin r) : Fin r ⊕ Fin r :=
  if j.val = 0 then Sum.inr j else Sum.inl j

private def altSpikeElem {r : ℕ} (j : Fin r) : Fin r ⊕ Fin r :=
  if j.val = 0 then Sum.inl j else Sum.inr j

private lemma binarySpikeVec_stdSpikeElem {r : ℕ} (j : Fin r) :
    binarySpikeVec r (stdSpikeElem j) = Pi.single j 1 := by
  ext k; rw [binarySpikeVec_eq_single_add_sign, Pi.single_apply]
  by_cases hj : j.val = 0 <;> simp [stdSpikeElem, hj, legCoord, spikeSign, eq_comm]

private lemma binarySpikeVec_altSpikeElem {r : ℕ} (j : Fin r) :
    binarySpikeVec r (altSpikeElem j) = (fun _ ↦ 1) + Pi.single j 1 := by
  ext k; rw [binarySpikeVec_eq_single_add_sign, Pi.add_apply, Pi.single_apply, add_comm]
  by_cases hj : j.val = 0 <;> simp [altSpikeElem, hj, legCoord, spikeSign, eq_comm]

private lemma span_binarySpikeVec_univ (r : ℕ) :
    span (ZMod 2) (Set.range (binarySpikeVec r)) = ⊤ := by
  rw [eq_top_iff]; intro u _
  rw [show u = ∑ j : Fin r, u j • binarySpikeVec r (stdSpikeElem j) by
    ext k; simp [binarySpikeVec_stdSpikeElem, Pi.single_apply]]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨stdSpikeElem j, rfl⟩)

/-- The rank-`r` *binary spike* `binarySpike r` on `Fin r ⊕ Fin r`. -/
def binarySpike (r : ℕ) : Matroid (Fin r ⊕ Fin r) :=
  vectorMatroid (ZMod 2) (binarySpikeVec r) Set.univ

/-- Definitional expansion of `Matroid.binarySpike`. -/
theorem binarySpike_def (r : ℕ) :
    binarySpike r = vectorMatroid (ZMod 2) (binarySpikeVec r) Set.univ := by rw [binarySpike]

/-- The ground set of `binarySpike r` is `Set.univ`. -/
@[simp, grind =] theorem binarySpike_ground (r : ℕ) : (binarySpike r).E = Set.univ := by
  rw [binarySpike_def, vectorMatroid_ground]

/-- Every binary spike `binarySpike r` is finite. -/
instance instFiniteBinarySpike (r : ℕ) : (binarySpike r).Finite :=
  ⟨by rw [binarySpike_ground]; exact Set.finite_univ⟩

/-- `binarySpike r` is finite as a matroid. -/
theorem binarySpike_finite (r : ℕ) : (binarySpike r).Finite := inferInstance

/-- Every binary spike `binarySpike r` is binary. -/
theorem binarySpike_isBinary (r : ℕ) : (binarySpike r).IsBinary := by
  rw [binarySpike_def]; exact vectorMatroid_isRepresentableOver (ZMod 2) (binarySpikeVec r) Set.univ

/-- Independence in `binarySpike r` is `ZMod 2`-linear independence of `binarySpikeVec r`. -/
theorem binarySpike_indep_iff (r : ℕ) {I : Set (Fin r ⊕ Fin r)} :
    (binarySpike r).Indep I ↔ LinearIndependent (ZMod 2) (fun x : I ↦ binarySpikeVec r x) := by
  rw [binarySpike_def, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]

private lemma vectorMatroid_univ_rank {r : ℕ} (v : Fin r ⊕ Fin r → Fin r → ZMod 2)
    (hv : span (ZMod 2) (Set.range v) = ⊤) :
    (vectorMatroid (ZMod 2) v Set.univ).rank = r := by
  rw [vectorMatroid_rank_eq_finrank, Set.image_univ, hv, finrank_top, Module.finrank_fin_fun]

/-- The rank of `binarySpike r` equals `r`. -/
theorem binarySpike_rank (r : ℕ) : (binarySpike r).rank = r := by
  rw [binarySpike_def]; exact vectorMatroid_univ_rank _ (span_binarySpikeVec_univ r)

/-- The `ℕ∞`-rank of `binarySpike r` equals `r`. -/
theorem binarySpike_eRank (r : ℕ) : (binarySpike r).eRank = r := by
  rw [← cast_rank_eq, binarySpike_rank]

private lemma linearIndependent_zmod_two_iff {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : ι → V) :
    LinearIndependent (ZMod 2) v ↔ ∀ s : Finset ι, s.Nonempty → ∑ x ∈ s, v x ≠ 0 := by
  classical
  refine ⟨fun hli s ⟨x₀, hx₀⟩ hsum ↦ one_ne_zero (linearIndependent_iff'.mp hli s (fun _ ↦ 1)
    (by simpa [one_smul] using hsum) x₀ hx₀), fun h ↦ linearIndependent_iff'.mpr fun s g hsum i hi ↦
    by_contra fun hgi ↦ h (s.filter fun x ↦ g x ≠ 0) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩ ?_⟩
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ g x ≠ 0)]
  have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ g x ≠ 0), g x • v x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
  rw [h0, add_zero]; exact Finset.sum_congr rfl fun x hx ↦ by
    rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hx).2, one_smul]

private lemma binarySpike_indep_finset_iff {r : ℕ} (S : Finset (Fin r ⊕ Fin r)) :
    (binarySpike r).Indep (S : Set (Fin r ⊕ Fin r)) ↔
      ∀ T ⊆ S, T.Nonempty → ∑ x ∈ T, binarySpikeVec r x ≠ 0 := by
  rw [binarySpike_indep_iff, linearIndependent_zmod_two_iff]
  refine ⟨fun h T hTS ⟨x₀, hx₀⟩ ↦ ?_, fun h T' ⟨y₀, hy₀⟩ ↦ ?_⟩
  · let T' : Finset ↥(S : Set _) :=
      T.attach.map ⟨fun x ↦ ⟨x.val, hTS x.property⟩, fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
    have hs : ∑ x ∈ T', binarySpikeVec r x = ∑ x ∈ T, binarySpikeVec r x := by
      simp only [T', Finset.sum_map]; exact Finset.sum_attach T _
    exact hs ▸ h T' ⟨⟨x₀, hTS hx₀⟩, Finset.mem_map.mpr ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _, rfl⟩⟩
  · simpa using h (T'.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun x hx ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; hy ▸ y.property)
      ⟨y₀.val, Finset.mem_map.mpr ⟨y₀, hy₀, rfl⟩⟩

private lemma binarySpike_isCircuit_finset_iff {r : ℕ} (S : Finset (Fin r ⊕ Fin r)) :
    (binarySpike r).IsCircuit (S : Set (Fin r ⊕ Fin r)) ↔
      S.Nonempty ∧ ∑ x ∈ S, binarySpikeVec r x = 0 ∧
        ∀ T ⊂ S, T.Nonempty → ∑ x ∈ T, binarySpikeVec r x ≠ 0 := by
  classical
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, binarySpike_ground,
    and_iff_left (subset_univ _), binarySpike_indep_finset_iff]
  push Not
  refine ⟨?_, fun ⟨hSne, hSsum, hmin⟩ ↦ ⟨⟨S, Subset.rfl, hSne, hSsum⟩, fun e heS ↦ ?_⟩⟩
  · rintro ⟨⟨T, hTS, hTne, hTsum⟩, hmin⟩
    have hmin' : ∀ U ⊂ S, U.Nonempty → ∑ x ∈ U, binarySpikeVec r x ≠ 0 := fun U hUS hUne ↦ by
      obtain ⟨y, hyS, hyU⟩ := Finset.exists_of_ssubset hUS
      have hind := hmin y hyS; rw [← Finset.coe_erase, binarySpike_indep_finset_iff] at hind
      exact hind U (fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ hyU (h ▸ hz), hUS.subset hz⟩) hUne
    obtain rfl : T = S := by_contra fun hne ↦
      hmin' T (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩) hTne hTsum
    exact ⟨hTne, hTsum, hmin'⟩
  · rw [← Finset.coe_erase, binarySpike_indep_finset_iff]
    exact fun T hT ↦ hmin T (lt_of_le_of_lt hT (Finset.erase_ssubset heS))

private lemma binarySpikeVec_ne_zero {r : ℕ} (hr : 2 ≤ r) (x : Fin r ⊕ Fin r) :
    binarySpikeVec r x ≠ 0 := fun h0 ↦ by
  rcases x with i | i <;> by_cases hi : i.val = 0
  exacts [by have := congrFun h0 ⟨1, by omega⟩; simp [hi] at this,
    by have := congrFun h0 i; simp [hi] at this,
    by have := congrFun h0 i; simp [hi] at this,
    by have := congrFun h0 ⟨0, by omega⟩; simp [hi, Fin.ext_iff] at this]

/-- For `2 ≤ r`, the binary spike `binarySpike r` is loopless. -/
theorem binarySpike_loopless {r : ℕ} (hr : 2 ≤ r) : (binarySpike r).Loopless := by
  rw [loopless_iff_forall_not_isLoop]; intro e _ hloop
  have h1 := hloop.isCircuit.not_indep
  rw [← Finset.coe_singleton, binarySpike_indep_finset_iff] at h1
  apply h1; intro T hT hTne; rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
  exacts [absurd hTne (by simp), by simpa using binarySpikeVec_ne_zero hr e]

private lemma binarySpikeVec_injective {r : ℕ} (hr : 3 ≤ r) :
    Function.Injective (binarySpikeVec r) := by
  intro x y hxy; by_contra hne
  have hsum : binarySpikeVec r x + binarySpikeVec r y = 0 := by
    rw [hxy]; ext j; exact zmod_two_add_self (binarySpikeVec r y j)
  have hsum_j (j : Fin r) : ((if legCoord x = j then (1 : ZMod 2) else 0) +
      if legCoord y = j then 1 else 0) + (spikeSign x + spikeSign y) = 0 := by
    have := congrFun hsum j
    simp only [Pi.add_apply, Pi.zero_apply, binarySpikeVec_eq_single_add_sign] at this
    linear_combination this
  by_cases hleg : legCoord x = legCoord y
  · have hadd1 : binarySpikeVec r x + binarySpikeVec r y = fun _ ↦ 1 := by
      rcases x with i | i <;> rcases y with j | j <;> simp only [legCoord] at hleg <;>
        subst hleg
      exacts [(hne rfl).elim, binarySpikeVec_inl_add_inr r _,
        by rw [add_comm]; exact binarySpikeVec_inl_add_inr r _, (hne rfl).elim]
    rw [hsum] at hadd1; exact one_ne_zero (congrFun hadd1 ⟨0, by omega⟩).symm
  · have hc : ({legCoord x, legCoord y} : Finset (Fin r)).card <
        (Finset.univ : Finset (Fin r)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact Finset.card_le_two.trans_lt (by omega)
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hm_eq := hsum_j m
    simp only [Ne.symm hm.1, Ne.symm hm.2, ↓reduceIte, add_zero, zero_add] at hm_eq
    have hx_eq := hsum_j (legCoord x); rw [hm_eq, add_zero] at hx_eq; simp [Ne.symm hleg] at hx_eq

/-- For `3 ≤ r`, the binary spike `binarySpike r` is simple. -/
theorem binarySpike_simple {r : ℕ} (hr : 3 ≤ r) : (binarySpike r).Simple := by
  classical
  rw [simple_iff_loopless_and_forall_pair_indep, and_iff_right (binarySpike_loopless (by omega))]
  intro e f _ _; rw [show ({e, f} : Set _) = (({e, f} : Finset _) : Set _) by simp,
    binarySpike_indep_finset_iff]; intro T hT hTne
  have hcard_le : T.card ≤ 2 := (Finset.card_le_card hT).trans Finset.card_le_two
  rcases (by have := hTne.card_pos; omega : T.card = 1 ∨ T.card = 2) with h1 | h2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1; simpa using binarySpikeVec_ne_zero (by omega) x
  · have hef : e ≠ f := fun h ↦ by subst h; have := Finset.card_le_card hT; simp at this; omega
    rw [Finset.eq_of_subset_of_card_le hT (by rw [Finset.card_pair hef, h2]), Finset.sum_pair hef]
    intro hsum; apply hef (binarySpikeVec_injective hr _); ext j
    simpa [add_assoc, zmod_two_add_self] using congrArg (· + binarySpikeVec r f j) (congrFun hsum j)

end BinarySpikeConstruction

/-! ### 2. Self-Duality of the Binary Spike -/

section BinarySpikeDuality

private lemma eq_zero_of_span_dot_eq_zero {r : ℕ} {S : Set (Fin r → ZMod 2)}
    (hS : span (ZMod 2) S = ⊤) (u : Fin r → ZMod 2)
    (h : ∀ y ∈ S, ∑ l : Fin r, u l * y l = 0) : u = 0 := by
  have hspan : ∀ y ∈ span (ZMod 2) S, ∑ l : Fin r, u l * y l = 0 := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => simp
    | add a b _ _ ha hb => simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
    | smul a b _ hb =>
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hb, mul_zero]
  ext l₀; simpa [Pi.single_apply] using hspan (Pi.single l₀ 1) (hS ▸ Submodule.mem_top)

private lemma ncard_univ_sdiff {r : ℕ} {B : Set (Fin r ⊕ Fin r)} (hB : B.ncard = r) :
    (Set.univ \ B).ncard = r := by
  have h := Set.ncard_union_eq (disjoint_sdiff_self_right : Disjoint B (Set.univ \ B))
    (Set.toFinite B) (Set.toFinite _)
  rw [union_sdiff_cancel (subset_univ B), Set.ncard_univ, Nat.card_sum, Nat.card_fin] at h; omega

private lemma vectorMatroid_not_isBase_compl_of_ortho {r : ℕ}
    (v w : Fin r ⊕ Fin r → Fin r → ZMod 2)
    (hv : span (ZMod 2) (Set.range v) = ⊤) (hw : span (ZMod 2) (Set.range w) = ⊤)
    (hortho : ∀ k l : Fin r, ∑ x : Fin r ⊕ Fin r, v x k * w x l = 0)
    {B : Set (Fin r ⊕ Fin r)} (hB : B.ncard = r)
    (hnot : ¬ (vectorMatroid (ZMod 2) v Set.univ).IsBase (Set.univ \ B)) :
    ¬ (vectorMatroid (ZMod 2) w Set.univ).IsBase B := by
  classical
  let M := vectorMatroid (ZMod 2) v Set.univ; have _ : M.Finite := ⟨Set.finite_univ⟩
  have hnot_indep : ¬ M.Indep (Set.univ \ B) := fun hind ↦ by
    obtain ⟨B₁, hB₁, hsub⟩ := hind.exists_isBase_superset; have := ncard_univ_sdiff hB
    have hcard1 : B₁.ncard = r := by rw [hB₁.ncard_eq_rank, vectorMatroid_univ_rank v hv]
    exact hnot (Set.eq_of_subset_of_ncard_le hsub (by omega) hB₁.finite ▸ hB₁)
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _), Fintype.linearIndependent_iff]
    at hnot_indep
  push Not at hnot_indep; obtain ⟨g, hsum, x₀, hx₀ne⟩ := hnot_indep
  let c : (Fin r ⊕ Fin r) → ZMod 2 := fun x ↦ if hx : x ∈ Set.univ \ B then g ⟨x, hx⟩ else 0
  let L₁ : ((Fin r ⊕ Fin r) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun f ↦ ∑ x : Fin r ⊕ Fin r, f x • v x
      map_add' := fun _ _ ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  let T₂ : (Fin r → ZMod 2) →ₗ[ZMod 2] ((Fin r ⊕ Fin r) → ZMod 2) :=
    { toFun := fun u x ↦ ∑ l : Fin r, u l * w x l
      map_add' := fun _ _ ↦ by ext; simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, mul_assoc] }
  have hL₁_surj : LinearMap.range L₁ = ⊤ := by
    rw [eq_top_iff, ← hv, Submodule.span_le]; rintro _ ⟨x, rfl⟩; refine ⟨Pi.single x 1, ?_⟩
    simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk]
    exact (Finset.sum_eq_single x (fun _ _ hne ↦ by simp [hne])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)).trans (by simp)
  have hker_rank : Module.finrank (ZMod 2) ↥(LinearMap.ker L₁) = r := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L₁
    rw [hL₁_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin] at hrk; omega
  have hT₂_inj : LinearMap.ker T₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    exact eq_zero_of_span_dot_eq_zero hw u fun y ⟨x, hx⟩ ↦ by
      simpa [T₂, ← hx] using congrFun hu x
  have hrange_rank : Module.finrank (ZMod 2) ↥(LinearMap.range T₂) = r := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T₂
    rwa [hT₂_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrk
  have hT₂_le_ker : LinearMap.range T₂ ≤ LinearMap.ker L₁ := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; ext k
    simp only [L₁, T₂, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; simp_rw [mul_assoc, mul_comm (w _ _) (v _ _), ← Finset.mul_sum,
      hortho k, mul_zero, Finset.sum_const_zero]
  have hc_mem : c ∈ LinearMap.ker L₁ := by
    rw [LinearMap.mem_ker]; change ∑ x : Fin r ⊕ Fin r, c x • v x = 0
    have h0 : ∑ x ∈ Finset.univ.filter (· ∉ Set.univ \ B), c x • v x = 0 := Finset.sum_eq_zero
      fun x hx ↦ by simp only [c, dite_eq_right (Finset.mem_filter.mp hx).2, zero_smul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.univ \ B), h0, add_zero,
      ← hsum]
    exact (Finset.sum_bij (fun y _ ↦ y.val)
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun y _ ↦ by simp [c, y.property.2]).symm
  obtain ⟨u, hu⟩ :=
    (Submodule.eq_of_le_of_finrank_eq hT₂_le_ker (hrange_rank.trans hker_rank.symm)).symm ▸ hc_mem
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hval := congrFun hu x₀.val; rw [h0, map_zero, Pi.zero_apply] at hval
    exact hx₀ne ((by simp [c, x₀.property.2] : c x₀.val = g x₀).symm.trans hval.symm)
  intro hNB; have hspanB : span (ZMod 2) (w '' B) = ⊤ := by
    rw [eq_top_iff, ← hw, Submodule.span_le]; rintro _ ⟨e, rfl⟩
    have he : e ∈ (vectorMatroid (ZMod 2) w Set.univ).closure B :=
      hNB.closure_eq ▸ Set.mem_univ e
    rw [mem_vectorMatroid_closure_iff, Set.inter_univ] at he; exact he.2
  exact hu_ne <| eq_zero_of_span_dot_eq_zero hspanB u fun y ⟨x, hxB, hy⟩ ↦ by
    simpa [T₂, ← hy, show c x = 0 by simp [c, hxB]] using congrFun hu x

private lemma vectorMatroid_dual_eq_of_ortho {r : ℕ}
    (v w : Fin r ⊕ Fin r → Fin r → ZMod 2)
    (hv : span (ZMod 2) (Set.range v) = ⊤) (hw : span (ZMod 2) (Set.range w) = ⊤)
    (hortho : ∀ k l : Fin r, ∑ x : Fin r ⊕ Fin r, v x k * w x l = 0) :
    (vectorMatroid (ZMod 2) v Set.univ)✶ = vectorMatroid (ZMod 2) w Set.univ := by
  let M := vectorMatroid (ZMod 2) v Set.univ; let N := vectorMatroid (ZMod 2) w Set.univ
  have _ : M.Finite := ⟨Set.finite_univ⟩; have _ : N.Finite := ⟨Set.finite_univ⟩
  have hMrk := vectorMatroid_univ_rank v hv; have hNrk := vectorMatroid_univ_rank w hw
  have hMdrk : M✶.rank = r := by
    have h := M.rank_add_dual_rank
    rw [vectorMatroid_ground, Set.ncard_univ, Nat.card_sum, Nat.card_fin, hMrk] at h; omega
  refine ext_isBase rfl fun B _ ↦ ?_
  by_cases hB : B.ncard = r
  · rw [dual_isBase_iff (subset_univ B), vectorMatroid_ground]
    refine ⟨fun hMB ↦ by_contra fun hNB ↦ vectorMatroid_not_isBase_compl_of_ortho w v hw hv
      (fun k l ↦ by simp_rw [mul_comm (w _ k)]; exact hortho l k) (ncard_univ_sdiff hB)
      (by rwa [sdiff_sdiff_cancel_left (subset_univ B)]) hMB, fun hNB ↦ by_contra fun hMB ↦
        vectorMatroid_not_isBase_compl_of_ortho v w hv hw hortho hB hMB hNB⟩
  · exact ⟨fun hMB ↦ (hB (by rw [hMB.ncard_eq_rank, hMdrk])).elim,
      fun hNB ↦ (hB (by rw [hNB.ncard_eq_rank, hNrk])).elim⟩

private lemma binarySpikeVec_inr_eq_one_add_inl (r : ℕ) (i j : Fin r) :
    binarySpikeVec r (Sum.inr i) j = 1 + binarySpikeVec r (Sum.inl i) j := by
  have h := congrFun (binarySpikeVec_inl_add_inr r i) j; simp only [Pi.add_apply] at h
  have h0 := congrArg (binarySpikeVec r (Sum.inl i) j + ·) h
  rwa [← add_assoc, zmod_two_add_self, zero_add, add_comm] at h0

private lemma binarySpikeVec_sum_inl_eval (r : ℕ) (k : Fin r) :
    ∑ i : Fin r, binarySpikeVec r (Sum.inl i) k = 0 := by
  simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun (binarySpikeVec_sum_inl_eq_zero r) k

private lemma binarySpikeVec_ortho_sumComm (r : ℕ) (k l : Fin r) :
    ∑ x : Fin r ⊕ Fin r,
      binarySpikeVec r x k * binarySpikeVec r (Equiv.sumComm (Fin r) (Fin r) x) l = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, ← Finset.sum_add_distrib]
  have hterm (i : Fin r) : binarySpikeVec r (Sum.inl i) k * binarySpikeVec r (Sum.inr i) l +
      binarySpikeVec r (Sum.inr i) k * binarySpikeVec r (Sum.inl i) l =
      binarySpikeVec r (Sum.inl i) k + binarySpikeVec r (Sum.inl i) l := by
    rw [binarySpikeVec_inr_eq_one_add_inl, binarySpikeVec_inr_eq_one_add_inl]
    generalize binarySpikeVec r (Sum.inl i) k = a; generalize binarySpikeVec r (Sum.inl i) l = b
    fin_cases a <;> fin_cases b <;> rfl
  simp_rw [hterm, Finset.sum_add_distrib, binarySpikeVec_sum_inl_eval, add_zero]

private lemma binarySpikeVec_ortho_self {r : ℕ} (hr : Even r) (k l : Fin r) :
    ∑ x : Fin r ⊕ Fin r, binarySpikeVec r x k * binarySpikeVec r x l = 0 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hterm (i : Fin r) : binarySpikeVec r (Sum.inl i) k * binarySpikeVec r (Sum.inl i) l +
      binarySpikeVec r (Sum.inr i) k * binarySpikeVec r (Sum.inr i) l =
      1 + binarySpikeVec r (Sum.inl i) k + binarySpikeVec r (Sum.inl i) l := by
    rw [binarySpikeVec_inr_eq_one_add_inl, binarySpikeVec_inr_eq_one_add_inl]
    generalize binarySpikeVec r (Sum.inl i) k = a; generalize binarySpikeVec r (Sum.inl i) l = b
    fin_cases a <;> fin_cases b <;> rfl
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, binarySpikeVec_sum_inl_eval, add_zero]
  exact even_iff_zmod_two_eq_zero.mp hr

/-- The dual of `binarySpike r` is `(binarySpike r).mapEquiv (Equiv.sumComm (Fin r) (Fin r))`. -/
theorem binarySpike_dual_eq_mapEquiv (r : ℕ) :
    (binarySpike r)✶ = (binarySpike r).mapEquiv (Equiv.sumComm (Fin r) (Fin r)) := by
  let σ := Equiv.sumComm (Fin r) (Fin r)
  have hmap : (binarySpike r).mapEquiv σ =
      vectorMatroid (ZMod 2) (fun x ↦ binarySpikeVec r (σ x)) Set.univ := by
    refine ext_indep (by simp [binarySpike_ground]) fun I _ ↦ ?_
    rw [mapEquiv_indep_iff, binarySpike_indep_iff, vectorMatroid_indep_iff,
      and_iff_right (subset_univ I)]
    let e : I ≃ ↑(σ.symm '' I) :=
      { toFun := fun x ↦ ⟨σ.symm x.val, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨σ y.val, by obtain ⟨x, hx, hxy⟩ := y.property; simpa [← hxy] using hx⟩
        left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp }
    exact (linearIndependent_equiv e).symm
  have hspan : span (ZMod 2) (Set.range fun x ↦ binarySpikeVec r (σ x)) = ⊤ := by
    rw [show Set.range (fun x ↦ binarySpikeVec r (σ x)) = Set.range (binarySpikeVec r) from by
      ext u; exact ⟨fun ⟨x, hx⟩ ↦ ⟨σ x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨σ x, by simpa [σ] using hx⟩⟩]
    exact span_binarySpikeVec_univ r
  rw [hmap, binarySpike_def]
  exact vectorMatroid_dual_eq_of_ortho (binarySpikeVec r) (fun x ↦ binarySpikeVec r (σ x))
    (span_binarySpikeVec_univ r) hspan (binarySpikeVec_ortho_sumComm r)

/-- Every binary spike `binarySpike r` is isomorphic to its dual `(binarySpike r)✶`. -/
theorem binarySpike_dual_isIso (r : ℕ) : (binarySpike r)✶.IsIso (binarySpike r) :=
  ⟨(Iso.ofEquiv (binarySpike_dual_eq_mapEquiv r).symm).symm⟩

/-- Every even-rank binary spike `binarySpike r` (`Even r`) is identically self-dual. -/
theorem binarySpike_dual_eq_self {r : ℕ} (hr : Even r) : (binarySpike r)✶ = binarySpike r := by
  rw [binarySpike_def]
  exact vectorMatroid_dual_eq_of_ortho (binarySpikeVec r) (binarySpikeVec r)
    (span_binarySpikeVec_univ r) (span_binarySpikeVec_univ r) (binarySpikeVec_ortho_self hr)

end BinarySpikeDuality

/-! ### 3. Circuits, Circuit–Hyperplanes, and Transversal Counting -/

section BinarySpikeCircuits

/-- The `i`-th *spike leg* `{Sum.inl i, Sum.inr i}` of `binarySpike r`. -/
def spikeLeg (r : ℕ) (i : Fin r) : Set (Fin r ⊕ Fin r) := {Sum.inl i, Sum.inr i}

/-- Definitional expansion of `Matroid.spikeLeg`. -/
theorem spikeLeg_def (r : ℕ) (i : Fin r) : spikeLeg r i = {Sum.inl i, Sum.inr i} := by rw [spikeLeg]

/-- Membership characterization of `Matroid.spikeLeg`. -/
@[simp, grind =] theorem mem_spikeLeg {r : ℕ} {i : Fin r} {x : Fin r ⊕ Fin r} :
    x ∈ spikeLeg r i ↔ x = Sum.inl i ∨ x = Sum.inr i := by rw [spikeLeg_def]; rfl

/-- Every spike leg has cardinality `2`. -/
theorem spikeLeg_ncard {r : ℕ} (i : Fin r) : (spikeLeg r i).ncard = 2 := Set.ncard_pair (by simp)

/-- Distinct spike legs are disjoint. -/
theorem disjoint_spikeLeg {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    Disjoint (spikeLeg r i) (spikeLeg r j) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  rcases mem_spikeLeg.mp hxi with rfl | rfl <;>
    rcases mem_spikeLeg.mp hxj with h | h <;> exact hij (by injection h)

/-- The union of two distinct spike legs has cardinality `4`. -/
theorem spikeLeg_union_ncard {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    (spikeLeg r i ∪ spikeLeg r j).ncard = 4 := by
  rw [Set.ncard_union_eq (disjoint_spikeLeg hij) (Set.toFinite _) (Set.toFinite _),
    spikeLeg_ncard, spikeLeg_ncard]

/-- A subset `T : Set (Fin r ⊕ Fin r)` is a *spike transversal* if it meets each leg once. -/
def IsSpikeTransversal {r : ℕ} (T : Set (Fin r ⊕ Fin r)) : Prop :=
  ∀ i : Fin r, ∃! x ∈ T, x = Sum.inl i ∨ x = Sum.inr i

/-- Definitional expansion of `Matroid.IsSpikeTransversal`. -/
theorem isSpikeTransversal_def {r : ℕ} (T : Set (Fin r ⊕ Fin r)) :
    IsSpikeTransversal T ↔ ∀ i : Fin r, ∃! x ∈ T, x = Sum.inl i ∨ x = Sum.inr i := by
  rw [IsSpikeTransversal]

/-- Exclusive-or characterization of `Matroid.IsSpikeTransversal`. -/
theorem isSpikeTransversal_iff_mem_xor {r : ℕ} {T : Set (Fin r ⊕ Fin r)} :
    IsSpikeTransversal T ↔ ∀ i : Fin r, (Sum.inl i ∈ T ↔ Sum.inr i ∉ T) := by
  rw [isSpikeTransversal_def]; refine forall_congr' fun i ↦ ⟨fun ⟨x, ⟨hxT, hxi⟩, huniq⟩ ↦ ?_, ?_⟩
  · refine ⟨fun h1 h2 ↦ absurd ((huniq (Sum.inl i) ⟨h1, Or.inl rfl⟩).trans
        (huniq (Sum.inr i) ⟨h2, Or.inr rfl⟩).symm) (by simp),
      fun h2 ↦ by rcases hxi with rfl | rfl; exacts [hxT, (h2 hxT).elim]⟩
  · intro h; by_cases h1 : Sum.inl i ∈ T
    · exact ⟨Sum.inl i, ⟨h1, Or.inl rfl⟩, fun _ ⟨_, hy⟩ ↦ by rcases hy with rfl | rfl <;> simp_all⟩
    · exact ⟨Sum.inr i, ⟨not_not.mp (mt h.mpr h1), Or.inr rfl⟩,
        fun _ ⟨_, hy⟩ ↦ by rcases hy with rfl | rfl <;> simp_all⟩

private lemma mem_range_bool_inr {r : ℕ} (f : Fin r → Bool) (i : Fin r) :
    Sum.inr i ∈ Set.range (fun j ↦ if f j then Sum.inr j else Sum.inl j) ↔ f i = true :=
  ⟨fun ⟨j, hj⟩ ↦ by cases hfj : f j <;> simp_all, fun h ↦ ⟨i, by simp [h]⟩⟩

private lemma mem_range_bool_inl {r : ℕ} (f : Fin r → Bool) (i : Fin r) :
    Sum.inl i ∈ Set.range (fun j ↦ if f j then Sum.inr j else Sum.inl j) ↔ f i = false :=
  ⟨fun ⟨j, hj⟩ ↦ by cases hfj : f j <;> simp_all, fun h ↦ ⟨i, by simp [h]⟩⟩

/-- Boolean selector characterization of `Matroid.IsSpikeTransversal`. -/
theorem isSpikeTransversal_iff_exists_bool {r : ℕ} {T : Set (Fin r ⊕ Fin r)} :
    IsSpikeTransversal T ↔
      ∃ f : Fin r → Bool, T = Set.range (fun i ↦ if f i then Sum.inr i else Sum.inl i) := by
  classical
  rw [isSpikeTransversal_iff_mem_xor]
  refine ⟨fun h ↦ ⟨fun i ↦ decide (Sum.inr i ∈ T), Set.ext fun x ↦ ?_⟩, fun ⟨f, hf⟩ i ↦ ?_⟩
  · rcases x with i | i
    · rw [mem_range_bool_inl, decide_eq_false_iff_not, ← h i]
    · rw [mem_range_bool_inr, decide_eq_true_iff]
  · rw [hf, mem_range_bool_inl, mem_range_bool_inr, Bool.eq_false_iff]

/-- Canonical bijection between spike transversals and Boolean selectors `Fin r → Bool`. -/
noncomputable def spikeTransversalEquiv (r : ℕ) :
    {T : Set (Fin r ⊕ Fin r) // IsSpikeTransversal T} ≃ (Fin r → Bool) where
  toFun T i := @decide (Sum.inr i ∈ T.val) (Classical.propDecidable _)
  invFun f := ⟨Set.range (fun i ↦ if f i then Sum.inr i else Sum.inl i),
    isSpikeTransversal_iff_exists_bool.mpr ⟨f, rfl⟩⟩
  left_inv T := by
    classical
    apply Subtype.ext; obtain ⟨f, hf⟩ := isSpikeTransversal_iff_exists_bool.mp T.property
    have hfun : (fun i ↦ @decide (Sum.inr i ∈ T.val) (Classical.propDecidable _)) = f := funext
      fun i ↦ by rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (Classical.propDecidable _), hf,
        mem_range_bool_inr]
    exact (congrArg (fun g : Fin r → Bool ↦
      Set.range fun i ↦ if g i then Sum.inr i else Sum.inl i) hfun).trans hf.symm
  right_inv f := funext fun i ↦ by
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (Classical.propDecidable _), mem_range_bool_inr]

/-- Evaluation of `spikeTransversalEquiv`. -/
@[simp] theorem spikeTransversalEquiv_apply {r : ℕ}
    (T : {T : Set (Fin r ⊕ Fin r) // IsSpikeTransversal T}) (i : Fin r) :
    spikeTransversalEquiv r T i = true ↔ Sum.inr i ∈ T.val := by
  rw [spikeTransversalEquiv]; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Every spike transversal has cardinality `r`. -/
theorem IsSpikeTransversal.ncard {r : ℕ} {T : Set (Fin r ⊕ Fin r)}
    (hT : IsSpikeTransversal T) : T.ncard = r := by
  obtain ⟨f, rfl⟩ := isSpikeTransversal_iff_exists_bool.mp hT
  have hinj : Function.Injective (fun i : Fin r ↦ if f i then Sum.inr i else Sum.inl i) := by
    intro i j hij; have h := congrArg legCoord hij
    by_cases hi : f i = true <;> by_cases hj : f j = true <;> simp_all [legCoord]
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- The complement `Set.univ \ T` of a spike transversal is a spike transversal. -/
theorem IsSpikeTransversal.compl {r : ℕ} {T : Set (Fin r ⊕ Fin r)}
    (hT : IsSpikeTransversal T) : IsSpikeTransversal (Set.univ \ T) := by
  rw [isSpikeTransversal_iff_mem_xor] at hT ⊢; intro i; simp [hT i]

/-- `Set.range Sum.inl` is a spike transversal. -/
theorem range_inl_isSpikeTransversal (r : ℕ) :
    IsSpikeTransversal (Set.range (Sum.inl : Fin r → Fin r ⊕ Fin r)) :=
  isSpikeTransversal_iff_mem_xor.mpr fun _ ↦ by simp

/-- `Set.range Sum.inr` is a spike transversal. -/
theorem range_inr_isSpikeTransversal (r : ℕ) :
    IsSpikeTransversal (Set.range (Sum.inr : Fin r → Fin r ⊕ Fin r)) :=
  isSpikeTransversal_iff_mem_xor.mpr fun _ ↦ by simp

private lemma spike_sum_apply {r : ℕ} (T : Finset (Fin r ⊕ Fin r)) (k : Fin r) :
    (∑ x ∈ T, binarySpikeVec r x) k = (if Sum.inl k ∈ T then (1 : ZMod 2) else 0) +
      (if Sum.inr k ∈ T then 1 else 0) + ∑ x ∈ T, spikeSign x := by
  have hc : ((T.filter fun x ↦ legCoord x = k).card : ZMod 2) =
      (if Sum.inl k ∈ T then 1 else 0) + (if Sum.inr k ∈ T then 1 else 0) := by
    rw [show T.filter (fun x ↦ legCoord x = k) =
        ({Sum.inl k, Sum.inr k} : Finset _).filter (· ∈ T) by
      ext (i | i) <;> simp [legCoord, and_comm, eq_comm],
      Finset.card_filter, Finset.sum_pair (by simp), Nat.cast_add]; simp
  rw [Finset.sum_apply]; simp_rw [binarySpikeVec_eq_single_add_sign, Finset.sum_add_distrib,
    Finset.sum_boole, hc]

private lemma sum_spikeSign_eq_sum_legs {r : ℕ} (T : Finset (Fin r ⊕ Fin r)) :
    ∑ x ∈ T, spikeSign x = ∑ i : Fin r, ((if Sum.inl i ∈ T then spikeSign (Sum.inl i) else 0) +
      (if Sum.inr i ∈ T then spikeSign (Sum.inr i) else 0)) := by
  classical
  rw [show ∑ x ∈ T, spikeSign x = ∑ x ∈ Finset.univ ∩ T, spikeSign x by rw [Finset.univ_inter],
    ← Finset.sum_ite_mem Finset.univ T spikeSign, Fintype.sum_sum_type, Finset.sum_add_distrib]

private lemma card_filter_inr_eq_ncard {r : ℕ} (T : Set (Fin r ⊕ Fin r))
    [DecidablePred fun i : Fin r ↦ Sum.inr i ∈ T] :
    (Finset.univ.filter fun i : Fin r ↦ Sum.inr i ∈ T).card = (T ∩ Set.range Sum.inr).ncard := by
  conv_rhs => rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine Finset.card_bij (fun i _ ↦ Sum.inr i)
    (fun i hi ↦ (Set.Finite.mem_toFinset _).mpr ⟨(Finset.mem_filter.mp hi).2, i, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) fun _ hx ↦ ?_
  obtain ⟨hxT, i, rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩, rfl⟩

private lemma sum_spikeSign_transversal {r : ℕ} (hr : 1 ≤ r) (T : Finset (Fin r ⊕ Fin r))
    (hT : IsSpikeTransversal (T : Set (Fin r ⊕ Fin r))) :
    ∑ x ∈ T, spikeSign x =
      1 + (((T : Set (Fin r ⊕ Fin r)) ∩ Set.range Sum.inr).ncard : ZMod 2) := by
  classical
  have hxor := isSpikeTransversal_iff_mem_xor.mp hT; rw [sum_spikeSign_eq_sum_legs]
  simp_rw [show ∀ i : Fin r, (if Sum.inl i ∈ T then spikeSign (Sum.inl i) else 0) +
      (if Sum.inr i ∈ T then spikeSign (Sum.inr i) else 0) =
      (if i.val = 0 then (1 : ZMod 2) else 0) + (if Sum.inr i ∈ T then 1 else 0) from fun i ↦ by
    have hi := hxor i; simp only [Finset.mem_coe] at hi
    by_cases hi0 : i.val = 0 <;> by_cases hinr : Sum.inr i ∈ T <;>
      simp [spikeSign, hi0, hinr, hi.mpr, hi.not.mpr, zmod_two_one_add_one],
    Finset.sum_add_distrib, sum_ite_zero_eq_one hr, Finset.sum_boole]
  congr 2; exact card_filter_inr_eq_ncard (T : Set (Fin r ⊕ Fin r))

private lemma sum_spikeSign_fullLegs {r : ℕ} (T : Finset (Fin r ⊕ Fin r))
    (hleg : ∀ i : Fin r, (Sum.inl i ∈ T ↔ Sum.inr i ∈ T)) :
    ∑ x ∈ T, spikeSign x = ((Finset.univ.filter fun i : Fin r ↦ Sum.inl i ∈ T).card : ZMod 2) := by
  rw [sum_spikeSign_eq_sum_legs]
  simp_rw [show ∀ i : Fin r, (if Sum.inl i ∈ T then spikeSign (Sum.inl i) else 0) +
      (if Sum.inr i ∈ T then spikeSign (Sum.inr i) else 0) =
      if Sum.inl i ∈ T then (1 : ZMod 2) else 0 from fun i ↦ by
    by_cases h1 : Sum.inl i ∈ T
    · by_cases hi0 : i.val = 0 <;> simp [h1, (hleg i).mp h1, spikeSign, hi0]
    · simp [h1, show Sum.inr i ∉ T from fun h ↦ h1 ((hleg i).mpr h)], Finset.sum_boole]

private lemma spike_sum_eq_zero_iff {r : ℕ} (hr : 1 ≤ r) (T : Finset (Fin r ⊕ Fin r)) :
    ∑ x ∈ T, binarySpikeVec r x = 0 ↔
      ((∀ i : Fin r, (Sum.inl i ∈ T ↔ Sum.inr i ∈ T)) ∧
        Even (Finset.univ.filter fun i : Fin r ↦ Sum.inl i ∈ T).card) ∨
      (IsSpikeTransversal (T : Set (Fin r ⊕ Fin r)) ∧
        Even ((T : Set (Fin r ⊕ Fin r)) ∩ Set.range Sum.inr).ncard) := by
  classical
  constructor
  · intro hsum
    have hcoord (i : Fin r) : (if Sum.inl i ∈ T then (1 : ZMod 2) else 0) +
        (if Sum.inr i ∈ T then 1 else 0) + ∑ x ∈ T, spikeSign x = 0 := by
      have hi := congrFun hsum i; rwa [Pi.zero_apply, spike_sum_apply] at hi
    have hσ01 : (∑ x ∈ T, spikeSign x) = 0 ∨ (∑ x ∈ T, spikeSign x) = 1 := by
      generalize ∑ x ∈ T, spikeSign x = a; fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
    rcases hσ01 with hσ | hσ
    · left; have hleg : ∀ i : Fin r, (Sum.inl i ∈ T ↔ Sum.inr i ∈ T) := fun i ↦ by
        have hi := hcoord i; rw [hσ, add_zero] at hi
        by_cases h1 : Sum.inl i ∈ T <;> by_cases h2 : Sum.inr i ∈ T <;>
          simp_all [zmod_two_one_add_one, one_ne_zero]
      exact ⟨hleg, even_iff_zmod_two_eq_zero.mpr (by rw [← sum_spikeSign_fullLegs T hleg, hσ])⟩
    · right; have hT : IsSpikeTransversal (T : Set (Fin r ⊕ Fin r)) := by
        rw [isSpikeTransversal_iff_mem_xor]; intro i; have hi := hcoord i; rw [hσ] at hi
        by_cases h1 : Sum.inl i ∈ T <;> by_cases h2 : Sum.inr i ∈ T <;>
          simp_all [zmod_two_one_add_one, one_ne_zero]
      refine ⟨hT, even_iff_zmod_two_eq_zero.mpr ?_⟩
      have hs := sum_spikeSign_transversal hr T hT; rw [hσ] at hs
      have hadd := congrArg (1 + ·) hs; rw [← add_assoc, zmod_two_one_add_one, zero_add] at hadd
      exact hadd.symm.trans zmod_two_one_add_one
  · rintro (⟨hleg, heven⟩ | ⟨hT, heven⟩)
    · ext k; rw [Pi.zero_apply, spike_sum_apply, sum_spikeSign_fullLegs T hleg,
        even_iff_zmod_two_eq_zero.mp heven, add_zero]
      by_cases h1 : Sum.inl k ∈ T
      · simp [h1, (hleg k).mp h1, zmod_two_one_add_one]
      · simp [h1, show Sum.inr k ∉ T from fun h ↦ h1 ((hleg k).mpr h)]
    · ext k; rw [Pi.zero_apply, spike_sum_apply, sum_spikeSign_transversal hr T hT,
        even_iff_zmod_two_eq_zero.mp heven, add_zero]
      have hxor := (isSpikeTransversal_iff_mem_xor.mp hT) k; simp only [Finset.mem_coe] at hxor
      by_cases h1 : Sum.inl k ∈ T
      · simp [h1, hxor.mp h1, zmod_two_one_add_one]
      · simp [h1, not_not.mp (mt hxor.mpr h1), zmod_two_one_add_one]

private lemma two_le_of_even_pos {n : ℕ} (hpos : 0 < n) (hev : Even n) : 2 ≤ n := by
  obtain ⟨m, hm⟩ := hev; omega

private lemma legFilter_nonempty {r : ℕ} {T : Finset (Fin r ⊕ Fin r)} (hTne : T.Nonempty)
    (hleg : ∀ i : Fin r, (Sum.inl i ∈ T ↔ Sum.inr i ∈ T)) :
    (Finset.univ.filter fun k : Fin r ↦ Sum.inl k ∈ T).Nonempty := by
  obtain ⟨k | k, hxT⟩ := hTne; exacts [⟨k, by simp [hxT]⟩, ⟨k, by simp [(hleg k).mpr hxT]⟩]

/-- For `3 ≤ r`, every union of two distinct spike legs is a circuit of `binarySpike r`. -/
theorem binarySpike_isCircuit_legPair {r : ℕ} (hr : 3 ≤ r) {i j : Fin r} (hij : i ≠ j) :
    (binarySpike r).IsCircuit (spikeLeg r i ∪ spikeLeg r j) := by
  classical
  let S : Finset (Fin r ⊕ Fin r) := {Sum.inl i, Sum.inr i, Sum.inl j, Sum.inr j}
  rw [← show (S : Set (Fin r ⊕ Fin r)) = spikeLeg r i ∪ spikeLeg r j by
    ext x; simp [S, mem_spikeLeg]; tauto, binarySpike_isCircuit_finset_iff]
  refine ⟨⟨Sum.inl i, by simp [S]⟩, ?_, fun T hTS hTne hsum ↦ ?_⟩
  · rw [show S = {Sum.inl i, Sum.inr i} ∪ {Sum.inl j, Sum.inr j} by ext x; simp [S]; tauto,
      Finset.sum_union (by simp [Finset.disjoint_left, hij]), Finset.sum_pair (by simp),
      Finset.sum_pair (by simp), binarySpikeVec_inl_add_inr, binarySpikeVec_inl_add_inr]
    ext k; simp [zmod_two_one_add_one]
  · rcases (spike_sum_eq_zero_iff (by omega) T).mp hsum with ⟨hleg, heven⟩ | ⟨hT, _⟩
    · let L := Finset.univ.filter fun k : Fin r ↦ Sum.inl k ∈ T
      have hLsub : L ⊆ {i, j} := fun k hk ↦ by
        have hkS : Sum.inl k ∈ S := hTS.subset (Finset.mem_filter.mp hk).2
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
          or_false, false_or] at hkS; rcases hkS with rfl | rfl <;> simp
      have hLeq : L = {i, j} := Finset.eq_of_subset_of_card_le hLsub (by
        rw [Finset.card_pair hij]
        exact two_le_of_even_pos (legFilter_nonempty hTne hleg).card_pos heven)
      have hiT : Sum.inl i ∈ T := (Finset.mem_filter.mp (hLeq ▸ by simp : i ∈ L)).2
      have hjT : Sum.inl j ∈ T := (Finset.mem_filter.mp (hLeq ▸ by simp : j ∈ L)).2
      exact hTS.not_subset fun x hx ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl; exacts [hiT, (hleg i).mp hiT, hjT, (hleg j).mp hjT]
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({i, j} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card by
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega)
      obtain ⟨x, ⟨hxT, hxk⟩, _⟩ := hT k; have hxS : x ∈ S := hTS.subset hxT
      rcases hxk with rfl | rfl <;> simp_all [S]

/-- For `1 ≤ r`, a spike transversal `T` is a circuit of `binarySpike r` iff `(T ∩ range Sum.inr)`
has even cardinality. -/
theorem binarySpike_isCircuit_of_isSpikeTransversal {r : ℕ} (hr : 1 ≤ r)
    {T : Set (Fin r ⊕ Fin r)} (hT : IsSpikeTransversal T) :
    (binarySpike r).IsCircuit T ↔ Even (T ∩ Set.range Sum.inr).ncard := by
  classical
  let Tf := (Set.toFinite T).toFinset
  have hTf_eq : (Tf : Set (Fin r ⊕ Fin r)) = T := Set.Finite.coe_toFinset (Set.toFinite T)
  have hTf_ne : Tf.Nonempty := by
    rw [← Finset.coe_nonempty, hTf_eq]; obtain ⟨x, hx, _⟩ := hT ⟨0, hr⟩; exact ⟨x, hx.1⟩
  rw [← hTf_eq, binarySpike_isCircuit_finset_iff]; constructor
  · rintro ⟨_, hsum, _⟩
    rcases (spike_sum_eq_zero_iff hr Tf).mp hsum with ⟨hleg, _⟩ | ⟨_, heven⟩
    · have hxor := isSpikeTransversal_iff_mem_xor.mp hT ⟨0, hr⟩
      have h0 : Sum.inl ⟨0, hr⟩ ∈ T ↔ Sum.inr ⟨0, hr⟩ ∈ T := by
        simpa [← hTf_eq] using hleg ⟨0, hr⟩
      tauto
    · exact heven
  · intro heven; have hT' : IsSpikeTransversal (Tf : Set (Fin r ⊕ Fin r)) := by rwa [hTf_eq]
    refine ⟨hTf_ne, (spike_sum_eq_zero_iff hr Tf).mpr (Or.inr ⟨hT', heven⟩),
      fun U hUT _ hsum ↦ ?_⟩
    rcases (spike_sum_eq_zero_iff hr U).mp hsum with ⟨hleg, _⟩ | ⟨hU, _⟩
    · obtain ⟨k | k, hkU⟩ := ‹U.Nonempty›
      exacts [(isSpikeTransversal_iff_mem_xor.mp hT k).mp
          (hTf_eq ▸ hUT.subset hkU) (hTf_eq ▸ hUT.subset ((hleg k).mp hkU)),
        (isSpikeTransversal_iff_mem_xor.mp hT k).mp
          (hTf_eq ▸ hUT.subset ((hleg k).mpr hkU)) (hTf_eq ▸ hUT.subset hkU)]
    · have hlt : U.card < Tf.card := Finset.card_lt_card hUT
      rw [← Set.ncard_coe_finset U, hU.ncard, ← Set.ncard_coe_finset Tf, hTf_eq, hT.ncard] at hlt
      omega

private lemma isCircuit_rk_eq_ncard_sub_one {α : Type*} {M : Matroid α} {C : Set α}
    (hC : M.IsCircuit C) (hCfin : C.Finite) : M.rk C = C.ncard - 1 := by
  obtain ⟨y, hy⟩ := hC.nonempty
  have hcl := (M.mem_closure_sdiff_singleton_iff_closure hy (hC.subset_ground hy)).mp
    (hC.mem_closure_sdiff_singleton_of_mem hy)
  rw [← M.rk_closure_eq C, ← hcl, M.rk_closure_eq, (hC.sdiff_singleton_indep hy).rk_eq_ncard]
  have := Set.ncard_sdiff_singleton_add_one hy hCfin; omega

private lemma span_binarySpikeVec_eq_top_of_fullLeg_of_transversal {r : ℕ}
    {X : Set (Fin r ⊕ Fin r)} (hleg : ∃ i₀ : Fin r, spikeLeg r i₀ ⊆ X)
    (htrans : ∀ j : Fin r, Sum.inl j ∈ X ∨ Sum.inr j ∈ X) :
    span (ZMod 2) (binarySpikeVec r '' X) = ⊤ := by
  obtain ⟨i₀, hi₀⟩ := hleg
  have h1 : (fun _ : Fin r ↦ (1 : ZMod 2)) ∈ span (ZMod 2) (binarySpikeVec r '' X) := by
    rw [← binarySpikeVec_inl_add_inr r i₀]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, hi₀ (Or.inl rfl), rfl⟩)
      (Submodule.subset_span ⟨_, hi₀ (Or.inr rfl), rfl⟩)
  have hej : ∀ j : Fin r, Pi.single j (1 : ZMod 2) ∈ span (ZMod 2) (binarySpikeVec r '' X) := by
    intro j; by_cases hstd : stdSpikeElem j ∈ X
    · rw [← binarySpikeVec_stdSpikeElem j]; exact Submodule.subset_span ⟨_, hstd, rfl⟩
    · have halt : altSpikeElem j ∈ X := by
        by_cases hj0 : j.val = 0 <;> simp only [altSpikeElem, hj0, ↓reduceIte]
        exacts [(htrans j).resolve_right (by simpa [stdSpikeElem, hj0] using hstd),
          (htrans j).resolve_left (by simpa [stdSpikeElem, hj0] using hstd)]
      have hmem : binarySpikeVec r (altSpikeElem j) ∈ span (ZMod 2) (binarySpikeVec r '' X) :=
        Submodule.subset_span ⟨altSpikeElem j, halt, rfl⟩
      rw [binarySpikeVec_altSpikeElem] at hmem; simpa [add_comm] using Submodule.sub_mem _ hmem h1
  rw [eq_top_iff]; intro u _
  rw [show u = ∑ j : Fin r, u j • Pi.single j (1 : ZMod 2) by ext k; simp [Pi.single_apply]]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hej j)

private lemma binarySpike_rk_of_fullLeg_of_transversal {r : ℕ} {X : Set (Fin r ⊕ Fin r)}
    (hleg : ∃ i₀ : Fin r, spikeLeg r i₀ ⊆ X)
    (htrans : ∀ j : Fin r, Sum.inl j ∈ X ∨ Sum.inr j ∈ X) :
    (binarySpike r).rk X = r := by
  rw [binarySpike_def, vectorMatroid_rk_eq_finrank, Set.inter_univ,
    span_binarySpikeVec_eq_top_of_fullLeg_of_transversal hleg htrans,
    finrank_top, Module.finrank_fin_fun]

/-- For `1 ≤ r`, a spike transversal `T` is a circuit–hyperplane of `binarySpike r` iff
`(T ∩ Set.range Sum.inr).ncard` is even. -/
theorem binarySpike_isCircuitHyperplane_of_isSpikeTransversal {r : ℕ} (hr : 1 ≤ r)
    {T : Set (Fin r ⊕ Fin r)} (hT : IsSpikeTransversal T) :
    (binarySpike r).IsCircuitHyperplane T ↔ Even (T ∩ Set.range Sum.inr).ncard := by
  refine ⟨fun hH ↦ (binarySpike_isCircuit_of_isSpikeTransversal hr hT).mp hH.isCircuit,
    fun hev ↦ ?_⟩
  have hC := (binarySpike_isCircuit_of_isSpikeTransversal hr hT).mpr hev
  refine ⟨hC, ?_⟩; rw [isHyperplane_iff_rk_add_one_eq_rank]
  have hrkT : (binarySpike r).rk T = r - 1 := by
    rw [isCircuit_rk_eq_ncard_sub_one hC (Set.toFinite T), hT.ncard]
  refine ⟨?_, by rw [hrkT, binarySpike_rank]; omega⟩; rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun x hx ↦ by_contra fun hxT ↦ ?_)
    ((binarySpike r).subset_closure T (subset_univ T))
  have hrk_ins := (mem_closure_iff_rk_insert_eq ((binarySpike r).isRkFinite_set T) (mem_univ x)).mp
    hx
  have hrk_eq : (binarySpike r).rk (insert x T) = r := by
    have hxor := isSpikeTransversal_iff_mem_xor.mp hT
    refine binarySpike_rk_of_fullLeg_of_transversal ⟨legCoord x, fun z hz ↦ ?_⟩ fun j ↦ ?_
    · rcases mem_spikeLeg.mp hz with rfl | rfl <;> rcases x with i | i
      exacts [mem_insert _ _, mem_insert_of_mem _ ((hxor i).mpr hxT),
        mem_insert_of_mem _ (not_not.mp (mt (hxor i).mpr hxT)), mem_insert _ _]
    · by_cases hj : Sum.inl j ∈ T
      exacts [Or.inl (mem_insert_of_mem _ hj),
        Or.inr (mem_insert_of_mem _ (not_not.mp (mt (hxor j).mpr hj)))]
  omega

/-- Classification of all circuits of `binarySpike r` for `1 ≤ r`. -/
theorem binarySpike_isCircuit_iff {r : ℕ} (hr : 1 ≤ r) (C : Set (Fin r ⊕ Fin r)) :
    (binarySpike r).IsCircuit C ↔
      (3 ≤ r ∧ ∃ i j : Fin r, i ≠ j ∧ C = spikeLeg r i ∪ spikeLeg r j) ∨
        (IsSpikeTransversal C ∧ Even (C ∩ Set.range Sum.inr).ncard) := by
  classical
  constructor
  · intro hC
    let S := (Set.toFinite C).toFinset
    have hSeq : (S : Set (Fin r ⊕ Fin r)) = C := Set.Finite.coe_toFinset (Set.toFinite C)
    obtain ⟨hSne, hsum, _⟩ := (binarySpike_isCircuit_finset_iff S).mp (by rwa [hSeq])
    rcases (spike_sum_eq_zero_iff hr S).mp hsum with ⟨hleg, heven⟩ | ⟨hT, hev⟩
    · let L := Finset.univ.filter fun k : Fin r ↦ Sum.inl k ∈ S
      have hLcard : 2 ≤ L.card := two_le_of_even_pos (legFilter_nonempty hSne hleg).card_pos heven
      obtain ⟨i, hiL, j, hjL, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hiS := (Finset.mem_filter.mp hiL).2; have hjS := (Finset.mem_filter.mp hjL).2
      have hsub : spikeLeg r i ∪ spikeLeg r j ⊆ C := by
        rw [← hSeq]; intro x hx; rcases hx with (rfl | rfl) | (rfl | rfl)
        exacts [hiS, (hleg i).mp hiS, hjS, (hleg j).mp hjS]
      by_cases hr3 : 3 ≤ r
      · left; exact ⟨hr3, i, j, hij,
          (hC.eq_of_dep_subset (binarySpike_isCircuit_legPair hr3 hij).dep hsub).symm⟩
      · obtain rfl : r = 2 := by have := L.card_le_univ; rw [Fintype.card_fin] at this; omega
        have hC01 : (binarySpike 2).IsCircuit (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)) :=
          (binarySpike_isCircuit_of_isSpikeTransversal (by omega)
            (range_inl_isSpikeTransversal 2)).mpr (by simp)
        refine (hC01.not_indep (hC.ssubset_indep ⟨fun _ ⟨k, hk⟩ ↦ ?_,
          fun hsubC ↦ by simpa using hsubC (hsub (Or.inl (Or.inr rfl)))⟩)).elim
        subst hk; rcases (by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all :
          k = i ∨ k = j) with rfl | rfl
        exacts [hsub (Or.inl (Or.inl rfl)), hsub (Or.inr (Or.inl rfl))]
    · right; exact ⟨by rwa [← hSeq], by rwa [← hSeq]⟩
  · rintro (⟨hr3, i, j, hij, rfl⟩ | ⟨hT, hev⟩)
    exacts [binarySpike_isCircuit_legPair hr3 hij,
      (binarySpike_isCircuit_of_isSpikeTransversal hr hT).mpr hev]

/-- For `3 ≤ r`, every circuit of `binarySpike r` is either a leg pair or an even-`inr` spike
transversal. -/
theorem binarySpike_isCircuit_iff_of_three_le {r : ℕ} (hr : 3 ≤ r) (C : Set (Fin r ⊕ Fin r)) :
    (binarySpike r).IsCircuit C ↔
      (∃ i j : Fin r, i ≠ j ∧ C = spikeLeg r i ∪ spikeLeg r j) ∨
        (IsSpikeTransversal C ∧ Even (C ∩ Set.range Sum.inr).ncard) := by
  rw [binarySpike_isCircuit_iff (by omega), and_iff_right hr]

/-- Classification of all circuit–hyperplanes of `binarySpike r` for `1 ≤ r`. -/
theorem binarySpike_isCircuitHyperplane_iff {r : ℕ} (hr : 1 ≤ r) (H : Set (Fin r ⊕ Fin r)) :
    (binarySpike r).IsCircuitHyperplane H ↔
      (r = 4 ∧ ∃ i j : Fin r, i ≠ j ∧ H = spikeLeg r i ∪ spikeLeg r j) ∨
        (IsSpikeTransversal H ∧ Even (H ∩ Set.range Sum.inr).ncard) := by
  constructor
  · intro hH
    rcases (binarySpike_isCircuit_iff hr H).mp hH.isCircuit with ⟨_, i, j, hij, rfl⟩ | ⟨hT, hev⟩
    · have hcard := hH.ncard_eq_rank; rw [spikeLeg_union_ncard hij, binarySpike_rank] at hcard
      exact Or.inl ⟨hcard.symm, i, j, hij, rfl⟩
    · exact Or.inr ⟨hT, hev⟩
  · rintro (⟨rfl, i, j, hij, rfl⟩ | ⟨hT, hev⟩)
    · have hC := binarySpike_isCircuit_legPair (r := 4) (by omega) hij
      refine ⟨hC, ?_⟩; rw [isHyperplane_iff_rk_add_one_eq_rank]
      refine ⟨?_, by rw [isCircuit_rk_eq_ncard_sub_one hC (Set.toFinite _),
        spikeLeg_union_ncard hij, binarySpike_rank]⟩
      have hc : (Finset.univ \ {i, j} : Finset (Fin 4)).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hij]
      obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (Finset.univ \ {i, j} : Finset (Fin 4)).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hk hl
      let ψ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun y ↦ y k + y l, map_add' := fun _ _ ↦ by simp; ring,
          map_smul' := fun _ _ ↦ by simp; ring }
      have hkerψ : span (ZMod 2) (binarySpikeVec 4 '' (spikeLeg 4 i ∪ spikeLeg 4 j)) ≤
          LinearMap.ker ψ := by
        rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hxij : legCoord x = i ∨ legCoord x = j := by
          rcases hx with (rfl | rfl) | (rfl | rfl) <;> simp [legCoord]
        have hxk : legCoord x ≠ k := fun h ↦ hxij.elim (hk.1 <| h ▸ ·) (hk.2 <| h ▸ ·)
        have hxl : legCoord x ≠ l := fun h ↦ hxij.elim (hl.1 <| h ▸ ·) (hl.2 <| h ▸ ·)
        simp [ψ, binarySpikeVec_eq_single_add_sign, hxk, hxl, zmod_two_add_self]
      rw [isFlat_iff_closure_eq]
      refine Subset.antisymm (fun x hx ↦ by_contra fun hxH ↦ ?_)
        ((binarySpike 4).subset_closure _ (subset_univ _))
      rw [binarySpike_def, mem_vectorMatroid_closure_iff, Set.inter_univ] at hx
      have hψ0 : ψ (binarySpikeVec 4 x) = 0 := hkerψ hx.2
      have hxi : legCoord x ≠ i := fun h ↦ hxH (Or.inl (by cases x <;> simp_all [legCoord]))
      have hxj : legCoord x ≠ j := fun h ↦ hxH (Or.inr (by cases x <;> simp_all [legCoord]))
      have hsub : ({k, l} : Finset (Fin 4)) = Finset.univ \ {i, j} := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨by simp [hk.1, hk.2], by simp [hl.1, hl.2]⟩)
        (by rw [hc, Finset.card_pair hkl])
      have hleg : legCoord x = k ∨ legCoord x = l := by
        simpa [← hsub, hxi, hxj] using show legCoord x ∈ Finset.univ \ {i, j} by simp [hxi, hxj]
      have hnot0 : ∀ s : ZMod 2, 1 + s + (0 + s) ≠ 0 ∧ 0 + s + (1 + s) ≠ 0 := by decide
      rcases hleg with h | h <;> simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk,
        binarySpikeVec_eq_single_add_sign, h, ↓reduceIte, hkl, hkl.symm] at hψ0
      exacts [(hnot0 _).1 hψ0, (hnot0 _).2 hψ0]
    · exact (binarySpike_isCircuitHyperplane_of_isSpikeTransversal hr hT).mpr hev

/-- For `5 ≤ r`, the circuit–hyperplanes of `binarySpike r` are precisely the even-`inr` spike
transversals. -/
theorem binarySpike_isCircuitHyperplane_iff_of_five_le {r : ℕ} (hr : 5 ≤ r)
    (H : Set (Fin r ⊕ Fin r)) :
    (binarySpike r).IsCircuitHyperplane H ↔
      IsSpikeTransversal H ∧ Even (H ∩ Set.range Sum.inr).ncard := by
  rw [binarySpike_isCircuitHyperplane_iff (by omega)]; simp [show r ≠ 4 by omega]

private lemma count_spikeTransversalEquiv {r : ℕ}
    (T : {T : Set (Fin r ⊕ Fin r) // IsSpikeTransversal T}) :
    (Finset.univ.filter fun i : Fin r ↦ spikeTransversalEquiv r T i = true).card =
      (T.val ∩ Set.range Sum.inr).ncard := by
  classical
  rw [Finset.filter_congr (fun i _ ↦ spikeTransversalEquiv_apply T i)]
  exact card_filter_inr_eq_ncard T.val

private noncomputable def evenTransversalTailEquiv (n : ℕ) :
    {T : Set (Fin (n + 1) ⊕ Fin (n + 1)) //
      IsSpikeTransversal T ∧ Even (T ∩ Set.range Sum.inr).ncard} ≃ (Fin n → Bool) := by
  let count (m : ℕ) (f : Fin m → Bool) : ℕ :=
    (Finset.univ.filter fun i : Fin m ↦ f i = true).card
  let e₀ : {f : Fin (n + 1) → Bool // Even (count (n + 1) f)} ≃ (Fin n → Bool) :=
    { toFun := fun f i ↦ f.val i.succ
      invFun := fun g ↦ ⟨Fin.cons (decide (Odd (count n g))) g, by
        rw [show count (n + 1) (Fin.cons (decide (Odd (count n g))) g) =
            (if decide (Odd (count n g)) = true then 1 else 0) + count n g by
          simp only [count, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]]
        by_cases hodd : Odd (count n g)
        · simp only [hodd, decide_true, ↓reduceIte]; obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
        · simp [hodd, Nat.not_odd_iff_even.mp hodd]⟩
      left_inv := fun f ↦ Subtype.ext <| funext <| Fin.cases (by
        have hf : Even ((if f.val 0 = true then 1 else 0) + count n (fun i ↦ f.val i.succ)) := by
          simpa only [count, Finset.card_filter, Fin.sum_univ_succ] using f.property
        cases hf0 : f.val 0 <;> simp only [hf0, Bool.false_eq_true, ↓reduceIte, zero_add,
          Fin.cons_zero] at hf ⊢
        · exact decide_eq_false (Nat.not_odd_iff_even.mpr hf)
        · obtain ⟨k, _⟩ := hf; exact decide_eq_true ⟨k - 1, by omega⟩) (fun _ ↦ by simp)
      right_inv := fun _ ↦ funext fun _ ↦ by simp }
  let e₁ : {T : Set (Fin (n + 1) ⊕ Fin (n + 1)) //
        IsSpikeTransversal T ∧ Even (T ∩ Set.range Sum.inr).ncard} ≃
      {f : Fin (n + 1) → Bool // Even (count (n + 1) f)} :=
    { toFun := fun T ↦ ⟨spikeTransversalEquiv (n + 1) ⟨T.val, T.property.1⟩,
        by simpa only [count, count_spikeTransversalEquiv] using T.property.2⟩
      invFun := fun f ↦ let T := (spikeTransversalEquiv (n + 1)).symm f.val
        ⟨T.val, T.property, by
          have hbij : count (n + 1) f.val = (T.val ∩ Set.range Sum.inr).ncard := by
            dsimp only [count]; rw [← count_spikeTransversalEquiv T]; simp [T]
          rw [← hbij]; exact f.property⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun f ↦ Subtype.ext ((spikeTransversalEquiv (n + 1)).right_inv f.val) }
  exact e₁.trans e₀

/-- For `1 ≤ r`, there are exactly `2 ^ (r - 1)` even-`inr` spike transversals (as `Nat.card`). -/
theorem binarySpike_evenTransversal_natCard {r : ℕ} (hr : 1 ≤ r) :
    Nat.card {T : Set (Fin r ⊕ Fin r) //
      IsSpikeTransversal T ∧ Even (T ∩ Set.range Sum.inr).ncard} = 2 ^ (r - 1) := by
  rcases r with _ | n; · omega
  rw [Nat.card_congr (evenTransversalTailEquiv n), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.card_fin, Nat.add_sub_cancel]

/-- For `1 ≤ r`, there are exactly `2 ^ (r - 1)` even-`inr` spike transversals (as `Set.ncard`). -/
theorem binarySpike_evenTransversal_ncard {r : ℕ} (hr : 1 ≤ r) :
    ({T : Set (Fin r ⊕ Fin r) |
      IsSpikeTransversal T ∧ Even (T ∩ Set.range Sum.inr).ncard}).ncard = 2 ^ (r - 1) := by
  rw [← Nat.card_coe_set_eq]; exact binarySpike_evenTransversal_natCard hr

/-- For `5 ≤ r`, `binarySpike r` has exactly `2 ^ (r - 1)` circuit–hyperplanes. -/
theorem binarySpike_isCircuitHyperplane_transversal_ncard {r : ℕ} (hr : 5 ≤ r) :
    ({H : Set (Fin r ⊕ Fin r) | (binarySpike r).IsCircuitHyperplane H}).ncard = 2 ^ (r - 1) := by
  rw [show {H : Set (Fin r ⊕ Fin r) | (binarySpike r).IsCircuitHyperplane H} =
      {H | IsSpikeTransversal H ∧ Even (H ∩ Set.range Sum.inr).ncard} from
    Set.ext fun H ↦ binarySpike_isCircuitHyperplane_iff_of_five_le hr H]
  exact binarySpike_evenTransversal_ncard (by omega)

end BinarySpikeCircuits

/-! ### 4. Circuit–Hyperplane Relaxations of Even Binary Spikes Fail Ingleton -/

section BinarySpikeRelaxationIngleton

/-- Relaxing a circuit–hyperplane `H` increases `rk X` by `1` whenever `X ∩ M.E = H`. -/
theorem IsCircuitHyperplane.relax_rk_of_inter_eq {α : Type*} {M : Matroid α} [RankFinite M]
    {H X : Set α} (hH : M.IsCircuitHyperplane H) (hX : X ∩ M.E = H) :
    (M.relax H).rk X = M.rk X + 1 := by
  have := hH.relax_rankFinite
  rw [← (M.relax H).rk_inter_ground X, relax_ground, ← M.rk_inter_ground X, hX,
    hH.relax_isBase.indep.rk_eq_ncard, hH.ncard_eq_rank,
    ← (isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2]

/-- Relaxing a circuit–hyperplane `H` increases `rk H` by `1`. -/
theorem IsCircuitHyperplane.relax_rk_self {α : Type*} {M : Matroid α} [RankFinite M]
    {H : Set α} (hH : M.IsCircuitHyperplane H) : (M.relax H).rk H = M.rk H + 1 :=
  hH.relax_rk_of_inter_eq (Set.inter_eq_self_of_subset_left hH.subset_ground)

/-- Relaxing a circuit–hyperplane `H` preserves `rk X` whenever `X ∩ M.E ≠ H`. -/
theorem IsCircuitHyperplane.relax_rk_of_ne {α : Type*} {M : Matroid α} [RankFinite M]
    {H X : Set α} (hH : M.IsCircuitHyperplane H) (hne : X ∩ M.E ≠ H) :
    (M.relax H).rk X = M.rk X := by
  have := hH.relax_rankFinite
  rw [← (M.relax H).rk_inter_ground X, relax_ground, ← M.rk_inter_ground X]
  set X' := X ∩ M.E; have hX'E : X' ⊆ M.E := Set.inter_subset_right; refine le_antisymm ?_ ?_
  · obtain ⟨J, hJ⟩ := (M.relax H).exists_isBasis X' (by rw [relax_ground]; exact hX'E)
    rcases hH.relax_indep_iff.mp hJ.indep with hJm | hJH
    · rw [hJ.rk_eq_ncard, ← hJm.rk_eq_ncard]; exact M.rk_mono hJ.subset
    · subst hJH
      obtain ⟨x, hxX, hxJ⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hJ.subset hne.symm)
      have hcl := hH.isHyperplane.closure_insert_eq_ground ⟨hX'E hxX, hxJ⟩
      have hrk_eq : M.rk X' = M.rank := le_antisymm (M.rk_le_rank X') <| M.rk_ground.symm.trans_le
        (by rw [← hcl, M.rk_closure_eq]; exact M.rk_mono (insert_subset hxX hJ.subset))
      rw [hrk_eq, ← hH.relax_rank]; exact (M.relax J).rk_le_rank X'
  · obtain ⟨I, hI⟩ := M.exists_isBasis X' hX'E
    rw [hI.rk_eq_ncard, ← (hH.relax_indep_iff.mpr (Or.inl hI.indep)).rk_eq_ncard]
    exact (M.relax H).rk_mono hI.subset

private def transversalSet {r : ℕ} (B : Finset (Fin r)) : Set (Fin r ⊕ Fin r) :=
  Sum.inl '' ((Finset.univ \ B : Finset (Fin r)) : Set (Fin r)) ∪ Sum.inr '' (B : Set (Fin r))

private def legSet {r : ℕ} (A : Finset (Fin r)) : Set (Fin r ⊕ Fin r) :=
  {x : Fin r ⊕ Fin r | legCoord x ∈ A}

private lemma transversalSet_empty (r : ℕ) :
    transversalSet (∅ : Finset (Fin r)) = Set.range Sum.inl := by
  ext (i | i) <;> simp [transversalSet]

private lemma transversalSet_univ (r : ℕ) :
    transversalSet (Finset.univ : Finset (Fin r)) = Set.range Sum.inr := by
  ext (i | i) <;> simp [transversalSet]

private lemma image_union_sdiff_eq {r : ℕ} (g : Fin r → Fin r ⊕ Fin r) (A : Finset (Fin r)) :
    g '' (A : Set (Fin r)) ∪ g '' ((Finset.univ \ A : Finset (Fin r)) : Set (Fin r)) =
      Set.range g := by
  ext x; constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; by_cases hi : i ∈ A
    exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩]

private lemma inl_union_inr_eq_legSet {r : ℕ} (A : Finset (Fin r)) :
    Sum.inl '' (A : Set (Fin r)) ∪ Sum.inr '' (A : Set (Fin r)) = legSet A := by
  ext (i | i) <;> simp [legSet, legCoord]

private lemma binarySpike_rk_partialLeg {r : ℕ} (hr : 1 ≤ r) (b : Bool)
    {A : Finset (Fin r)} (hm : ∃ m : Fin r, m ∉ A) :
    (binarySpike r).rk ((fun i ↦ if b then Sum.inr i else Sum.inl i) '' (A : Set (Fin r))) =
      A.card := by
  classical
  let g : Fin r → Fin r ⊕ Fin r := fun i ↦ if b then Sum.inr i else Sum.inl i
  have hleg_g (i : Fin r) : legCoord (g i) = i := by cases b <;> rfl
  have hg_inj : Function.Injective g := fun _ _ h ↦ by cases b <;> dsimp [g] at h <;> injection h
  have hind : (binarySpike r).Indep ((A.image g : Finset _) : Set (Fin r ⊕ Fin r)) := by
    rw [binarySpike_indep_finset_iff]; intro T hTS ⟨x₀, hx₀⟩ hsum
    rcases (spike_sum_eq_zero_iff hr T).mp hsum with ⟨hleg, _⟩ | ⟨hT, _⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hTS hx₀)
      have hbad (y : Fin r ⊕ Fin r) (hy : y ∈ A.image g) (hly : legCoord y = i) : y = g i := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact congrArg g ((hleg_g j).symm.trans hly)
      cases b
      · exact absurd (hbad _ (hTS ((hleg i).mp (by simpa [g] using hx₀))) rfl) (by simp [g])
      · exact absurd (hbad _ (hTS ((hleg i).mpr (by simpa [g] using hx₀))) rfl) (by simp [g])
    · obtain ⟨m, hmA⟩ := hm; obtain ⟨x, ⟨hxT, hx_or⟩, _⟩ := hT m
      obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp (hTS hxT)
      exact hmA ((by rcases hx_or with h | h <;>
        exact (congrArg legCoord h).symm.trans (hleg_g j) : m = j) ▸ hjA)
  rw [← Finset.coe_image, hind.rk_eq_ncard, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ hg_inj]

private lemma rk_range_union {r : ℕ} (b : Bool) {A : Finset (Fin r)} (hA : A.Nonempty) :
    (binarySpike r).rk (Set.range (if b then Sum.inr else Sum.inl) ∪
      (if b then Sum.inl else Sum.inr) '' (A : Set (Fin r))) = r := by
  obtain ⟨a, ha⟩ := hA
  refine binarySpike_rk_of_fullLeg_of_transversal ⟨a, fun z hz ↦ ?_⟩ (fun j ↦ ?_)
  · cases b <;> rcases mem_spikeLeg.mp hz with rfl | rfl <;>
      first | exact Or.inl ⟨a, rfl⟩ | exact Or.inr ⟨a, ha, rfl⟩
  · cases b; exacts [Or.inl (Or.inl ⟨j, rfl⟩), Or.inr (Or.inl ⟨j, rfl⟩)]

private lemma binarySpike_rk_legSet_le {r : ℕ} (A : Finset (Fin r)) :
    (binarySpike r).rk (legSet A) ≤ A.card + 1 := by
  rw [binarySpike_def, vectorMatroid_rk_eq_finrank, Set.inter_univ]
  let S : Set (Fin r → ZMod 2) :=
    insert (fun _ ↦ 1) ((fun i : Fin r ↦ Pi.single i (1 : ZMod 2)) '' (A : Set (Fin r)))
  have hle : span (ZMod 2) (binarySpikeVec r '' legSet A) ≤ span (ZMod 2) S := by
    rw [Submodule.span_le]; rintro _ ⟨x, hxA, rfl⟩
    rw [show binarySpikeVec r x = Pi.single (legCoord x) (1 : ZMod 2) +
        spikeSign x • (fun _ ↦ (1 : ZMod 2)) by
      ext j; simp [binarySpikeVec_eq_single_add_sign, Pi.single_apply, eq_comm]]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨_, hxA, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  have hcard : S.ncard ≤ A.card + 1 := (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])) 1)
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_ncard S (Set.toFinite S)).trans hcard)

private lemma binarySpike_rk_transversalSet {r : ℕ} (hr : 1 ≤ r) (B : Finset (Fin r))
    (hBev : Even B.card) : (binarySpike r).rk (transversalSet B) = r - 1 := by
  classical
  have hT : IsSpikeTransversal (transversalSet B) :=
    isSpikeTransversal_iff_mem_xor.mpr fun i ↦ by simp [transversalSet]
  have hev : Even (transversalSet B ∩ Set.range Sum.inr).ncard := by
    rw [show transversalSet B ∩ Set.range Sum.inr = Sum.inr '' (B : Set (Fin r)) by
      ext (i | i) <;> simp [transversalSet],
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]; exact hBev
  have hhyp := (isHyperplane_iff_rk_add_one_eq_rank.mp
    ((binarySpike_isCircuitHyperplane_of_isSpikeTransversal hr hT).mpr hev).isHyperplane).2
  rw [binarySpike_rank] at hhyp; exact Nat.eq_sub_of_add_eq hhyp

private lemma not_ingleton_of_witness {r : ℕ} {H : Set (Fin r ⊕ Fin r)}
    (X₁ X₂ X₃ X₄ : Set (Fin r ⊕ Fin r)) (hH : (binarySpike r).IsCircuitHyperplane H)
    {a b : ℕ} (hab : a + b = r) (ha : a + 1 < r) (hb : b + 1 < r)
    (h12 : X₁ ∪ X₂ = H) (hdisj : Disjoint H (X₃ ∪ X₄))
    (h1ne : X₁.Nonempty) (h3ne : X₃.Nonempty) (h4ne : X₄.Nonempty)
    (hr3 : (binarySpike r).rk X₃ = a) (hr4 : (binarySpike r).rk X₄ = b)
    (hr134 : (binarySpike r).rk (X₁ ∪ X₃ ∪ X₄) = r)
    (hr234 : (binarySpike r).rk (X₂ ∪ X₃ ∪ X₄) = r)
    (hr13 : (binarySpike r).rk (X₁ ∪ X₃) ≤ a + 1) (hr24 : (binarySpike r).rk (X₂ ∪ X₄) ≤ b + 1)
    (hr14 : (binarySpike r).rk (X₁ ∪ X₄) ≤ r - 1) (hr23 : (binarySpike r).rk (X₂ ∪ X₃) ≤ r - 1)
    (hr34 : (binarySpike r).rk (X₃ ∪ X₄) ≤ r - 1) :
    ¬ ((binarySpike r).relax H).SatisfiesIngleton := by
  have hne : ∀ {S : Set (Fin r ⊕ Fin r)}, S ≠ H →
      ((binarySpike r).relax H).rk S = (binarySpike r).rk S := fun {S} h ↦
    hH.relax_rk_of_ne (by simpa [binarySpike_ground] using h)
  obtain ⟨x₁, hx₁⟩ := h1ne; obtain ⟨x₃, hx₃⟩ := h3ne; obtain ⟨x₄, hx₄⟩ := h4ne
  have h3H : x₃ ∉ H := Set.disjoint_right.mp hdisj (Or.inl hx₃)
  have h4H : x₄ ∉ H := Set.disjoint_right.mp hdisj (Or.inr hx₄)
  have h134 : x₁ ∉ X₃ ∪ X₄ := Set.disjoint_left.mp hdisj (h12 ▸ Or.inl hx₁)
  have hhyp := (isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  rw [binarySpike_rank] at hhyp
  have hr12 : ((binarySpike r).relax H).rk (X₁ ∪ X₂) = r := by rw [h12, hH.relax_rk_self]; omega
  intro hing; rw [satisfiesIngleton_def] at hing; have h := hing X₁ X₂ X₃ X₄
  rw [ingletonInequality_def, hr12, hne (fun h' ↦ by rw [← h', hr3] at hhyp; omega),
    hne (fun h' ↦ by rw [← h', hr4] at hhyp; omega),
    hne (fun h' ↦ by rw [← h', hr134] at hhyp; omega),
    hne (fun h' ↦ by rw [← h', hr234] at hhyp; omega),
    hne (fun h' ↦ h3H (h' ▸ Or.inr hx₃)), hne (fun h' ↦ h4H (h' ▸ Or.inr hx₄)),
    hne (fun h' ↦ h3H (h' ▸ Or.inr hx₃)), hne (fun h' ↦ h4H (h' ▸ Or.inr hx₄)),
    hne (S := X₃ ∪ X₄) (fun h' ↦ h134 (h' ▸ h12 ▸ Or.inl hx₁))] at h; omega

private lemma finset_card_add_sdiff {r : ℕ} (A : Finset (Fin r)) :
    A.card + (Finset.univ \ A).card = r := by
  rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private lemma relax_not_ingleton_cases {r : ℕ} (hr : Even r)
    {A B : Finset (Fin r)} (hB : B = Finset.univ \ A) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hAev : Even A.card) :
    (∀ (_ : (binarySpike r).IsCircuitHyperplane (transversalSet B)),
      ¬ ((binarySpike r).relax (transversalSet B)).SatisfiesIngleton) ∧
    (∀ (_ : (binarySpike r).IsCircuitHyperplane (Set.range (Sum.inl : Fin r → Fin r ⊕ Fin r))),
      ¬ ((binarySpike r).relax (Set.range (Sum.inl : Fin r → Fin r ⊕ Fin r))).SatisfiesIngleton) ∧
    (A.card = 2 → B.card = 2 → ∀ (_ : (binarySpike r).IsCircuitHyperplane (legSet A)),
      ¬ ((binarySpike r).relax (legSet A)).SatisfiesIngleton) := by
  classical
  have hAB : A.card + B.card = r := by rw [hB, finset_card_add_sdiff]
  have hBev : Even B.card := by
    obtain ⟨m, hm⟩ := hr; obtain ⟨k, hk⟩ := hAev; exact ⟨m - k, by omega⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have ha₀B : a₀ ∉ B := by rw [hB]; exact fun h ↦ (Finset.mem_sdiff.mp h).2 ha₀
  have hb₀A : b₀ ∉ A := by rw [hB] at hb₀; exact (Finset.mem_sdiff.mp hb₀).2
  let inlA : Set (Fin r ⊕ Fin r) := Sum.inl '' (A : Set (Fin r))
  let inlB : Set (Fin r ⊕ Fin r) := Sum.inl '' (B : Set (Fin r))
  let inrA : Set (Fin r ⊕ Fin r) := Sum.inr '' (A : Set (Fin r))
  let inrB : Set (Fin r ⊕ Fin r) := Sum.inr '' (B : Set (Fin r))
  have h_inl : inlA ∪ inlB = Set.range Sum.inl := by subst hB; exact image_union_sdiff_eq _ A
  have h_inr : inrA ∪ inrB = Set.range Sum.inr := by subst hB; exact image_union_sdiff_eq _ A
  have h_tB : inlA ∪ inrB = transversalSet B := by
    simp only [inlA, inrB, transversalSet, hB, Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)]
  have h_tA : inrA ∪ inlB = transversalSet A := by
    dsimp only [inrA, inlB, transversalSet]; rw [Set.union_comm, hB]
  have r_inlB := binarySpike_rk_partialLeg (by omega) false ⟨a₀, ha₀B⟩
  have r_inrA := binarySpike_rk_partialLeg (by omega) true ⟨b₀, hb₀A⟩
  have r_inrB := binarySpike_rk_partialLeg (by omega) true ⟨a₀, ha₀B⟩
  have r_inl_eq : (binarySpike r).rk (inlA ∪ inlB) = r - 1 := by
    rw [h_inl, ← transversalSet_empty]; exact binarySpike_rk_transversalSet (by omega) ∅ (by simp)
  have r_inr_eq : (binarySpike r).rk (inrA ∪ inrB) = r - 1 := by
    rw [h_inr, ← transversalSet_univ]; exact binarySpike_rk_transversalSet (by omega)
      Finset.univ (by simpa [Fintype.card_fin] using hr)
  have r_tB : (binarySpike r).rk (inlA ∪ inrB) = r - 1 :=
    h_tB ▸ binarySpike_rk_transversalSet (by omega) B hBev
  have r_tA : (binarySpike r).rk (inrA ∪ inlB) = r - 1 :=
    h_tA ▸ binarySpike_rk_transversalSet (by omega) A hAev
  have r_lA : (binarySpike r).rk (inlA ∪ inrA) ≤ A.card + 1 :=
    (inl_union_inr_eq_legSet A) ▸ binarySpike_rk_legSet_le A
  have r_lB : (binarySpike r).rk (inlB ∪ inrB) ≤ B.card + 1 :=
    (inl_union_inr_eq_legSet B) ▸ binarySpike_rk_legSet_le B
  refine ⟨fun hH ↦ ?_, fun hH ↦ ?_, fun hAeq hBeq hH ↦ ?_⟩
  · refine not_ingleton_of_witness inlA inrB inrA inlB hH hAB (by omega) (by omega) h_tB
      (Set.disjoint_left.mpr fun x hx ↦ by
        rcases x with i | i <;> simpa [transversalSet, inrA, inlB, hB] using hx)
      ⟨_, ⟨a₀, ha₀, rfl⟩⟩ ⟨_, ⟨a₀, ha₀, rfl⟩⟩ ⟨_, ⟨b₀, hb₀, rfl⟩⟩
      (by simpa using r_inrA) (by simpa using r_inlB)
      (by rw [Set.union_right_comm, h_inl]; simpa using rk_range_union false ⟨a₀, ha₀⟩)
      (by rw [Set.union_comm inrB inrA, h_inr]; simpa using rk_range_union true ⟨b₀, hb₀⟩)
      r_lA (Set.union_comm _ _ ▸ r_lB) r_inl_eq.le (Set.union_comm _ _ ▸ r_inr_eq.le) r_tA.le
  · refine not_ingleton_of_witness inlA inlB inrA inrB hH hAB (by omega) (by omega) h_inl
      (Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ↦ by subst hi; simp [inrA, inrB])
      ⟨_, ⟨a₀, ha₀, rfl⟩⟩ ⟨_, ⟨a₀, ha₀, rfl⟩⟩ ⟨_, ⟨b₀, hb₀, rfl⟩⟩
      (by simpa using r_inrA) (by simpa using r_inrB)
      (by rw [Set.union_assoc, h_inr, Set.union_comm]; simpa using rk_range_union true ⟨a₀, ha₀⟩)
      (by rw [Set.union_assoc, h_inr, Set.union_comm]; simpa using rk_range_union true ⟨b₀, hb₀⟩)
      r_lA r_lB r_tB.le (Set.union_comm _ _ ▸ r_tA.le) r_inr_eq.le
  · refine not_ingleton_of_witness inlA inrA inlB inrB hH (by omega : B.card + B.card = r)
      (by omega) (by omega) (inl_union_inr_eq_legSet A)
      (Set.disjoint_left.mpr fun x hx ↦ by
        rcases x with i | i <;> simpa [legSet, legCoord, inlB, inrB, hB] using hx)
      ⟨_, ⟨a₀, ha₀, rfl⟩⟩ ⟨_, ⟨b₀, hb₀, rfl⟩⟩ ⟨_, ⟨b₀, hb₀, rfl⟩⟩
      (by simpa using r_inlB) (by simpa using r_inrB)
      (by rw [h_inl]; simpa using rk_range_union false ⟨b₀, hb₀⟩)
      (by rw [Set.union_right_comm, h_inr]; simpa using rk_range_union true ⟨b₀, hb₀⟩)
      (by rw [r_inl_eq]; omega) (by rw [r_inr_eq]; omega) r_tB.le r_tA.le (by omega)

/-- Relaxing any circuit–hyperplane `H` of an even-rank binary spike `binarySpike r` (`4 ≤ r`)
violates the Ingleton inequality. -/
theorem even_binarySpike_relax_not_satisfiesIngleton {r : ℕ} (hr4 : 4 ≤ r) (hr : Even r)
    {H : Set (Fin r ⊕ Fin r)} (hH : (binarySpike r).IsCircuitHyperplane H) :
    ¬ ((binarySpike r).relax H).SatisfiesIngleton := by
  classical
  have rangeInl :
      ¬ ((binarySpike r).relax (Set.range (Sum.inl : Fin r → Fin r ⊕ Fin r))).SatisfiesIngleton :=
    let A : Finset (Fin r) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hAc : A.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
    have hBc : (Finset.univ \ A).card = r - 2 := by have := finset_card_add_sdiff A; omega
    (relax_not_ingleton_cases hr (B := Finset.univ \ A) rfl (by omega) (by rw [hBc]; omega)
      (by rw [hAc]; decide)).2.1 ((binarySpike_isCircuitHyperplane_of_isSpikeTransversal (by omega)
        (range_inl_isSpikeTransversal r)).mpr (by simp))
  rcases (binarySpike_isCircuitHyperplane_iff (by omega) H).mp hH with
    ⟨rfl, i, j, hij, rfl⟩ | ⟨hT, hev⟩
  · let A : Finset (Fin 4) := {i, j}
    have hAc : A.card = 2 := Finset.card_pair hij
    have hBc : (Finset.univ \ A).card = 2 := by have := finset_card_add_sdiff A; omega
    have hleg : legSet A = spikeLeg 4 i ∪ spikeLeg 4 j := by
      ext (k | k) <;> simp [A, legSet, legCoord]
    rw [← hleg]; exact (relax_not_ingleton_cases hr (B := Finset.univ \ A)
      rfl (by omega) (by omega) (by rw [hAc]; decide)).2.2 hAc hBc (by rwa [hleg])
  · let B : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ Sum.inr i ∈ H
    have hH_eq : H = transversalSet B := by
      ext (i | i) <;> simp [B, transversalSet, isSpikeTransversal_iff_mem_xor.mp hT]
    have hBev : Even B.card := by simpa [B, card_filter_inr_eq_ncard H] using hev
    by_cases hBne : B.Nonempty
    · by_cases hAne : (Finset.univ \ B).Nonempty
      · let A := Finset.univ \ B; have hAB : B.card + A.card = r := finset_card_add_sdiff B
        have hAev : Even A.card := by
          obtain ⟨m, hm⟩ := hr; obtain ⟨k, hk⟩ := hBev; exact ⟨m - k, by omega⟩
        rw [hH_eq]; exact (relax_not_ingleton_cases hr (Finset.sdiff_sdiff_eq_self
          (Finset.subset_univ B)).symm (two_le_of_even_pos hAne.card_pos hAev)
          (two_le_of_even_pos hBne.card_pos hBev) hAev).1 (hH_eq ▸ hH)
      · have hB_univ : B = Finset.univ := Finset.eq_univ_of_forall fun i ↦ by
          by_contra hi; exact hAne ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
        let e : (binarySpike r).Iso (binarySpike r) :=
          Iso.ofEquiv ((binarySpike_dual_eq_mapEquiv r).symm.trans (binarySpike_dual_eq_self hr))
        have himg : e.image H = Set.range Sum.inl := by
          rw [Iso.image_def, hH_eq, hB_univ, transversalSet_univ]; ext x; constructor
          · rintro ⟨w, ⟨y, ⟨j, hj⟩, hg⟩, rfl⟩
            have hval : Equiv.sumComm (Fin r) (Fin r) y.val = w.val := congrArg Subtype.val hg
            exact ⟨j, by rw [← hval, ← hj]; rfl⟩
          · rintro ⟨i, rfl⟩
            exact ⟨⟨Sum.inl i, mem_univ _⟩, ⟨⟨Sum.inr i, mem_univ _⟩, ⟨i, rfl⟩, rfl⟩, rfl⟩
        have hiso := himg ▸ e.relax hH
        rw [← isInKinserClass_four_iff_satisfiesIngleton, hiso.isInKinserClass_iff 4,
          isInKinserClass_four_iff_satisfiesIngleton]; exact rangeInl
    · exact (show H = Set.range Sum.inl by
        rw [hH_eq, Finset.not_nonempty_iff_eq_empty.mp hBne, transversalSet_empty]) ▸ rangeInl

/-- Relaxing any circuit–hyperplane of an even-rank binary spike (`4 ≤ r`) places the matroid
outside Kinser class `4` (`\mathcal{K}_4`). -/
theorem even_binarySpike_relax_not_isInKinserClass_four {r : ℕ} (hr4 : 4 ≤ r) (hr : Even r)
    {H : Set (Fin r ⊕ Fin r)} (hH : (binarySpike r).IsCircuitHyperplane H) :
    ¬ ((binarySpike r).relax H).IsInKinserClass 4 :=
  (isInKinserClass_four_iff_satisfiesIngleton ((binarySpike r).relax H)).not.mpr
    (even_binarySpike_relax_not_satisfiesIngleton hr4 hr hH)

/-- Relaxing any circuit–hyperplane of an even-rank binary spike (`4 ≤ r`) yields a matroid that
is not linearly representable over any division ring `K`. -/
theorem even_binarySpike_relax_not_isRepresentableOver (K : Type*) [DivisionRing K] {r : ℕ}
    (hr4 : 4 ≤ r) (hr : Even r) {H : Set (Fin r ⊕ Fin r)}
    (hH : (binarySpike r).IsCircuitHyperplane H) :
    ¬ ((binarySpike r).relax H).IsRepresentableOver K :=
  fun hrep ↦ even_binarySpike_relax_not_isInKinserClass_four hr4 hr hH (hrep.isInKinserClass le_rfl)

/-- Relaxing any circuit–hyperplane of an even-rank binary spike (`4 ≤ r`) places the matroid
outside the dual Kinser class `4` (`\mathcal{K}_4^*`). -/
theorem even_binarySpike_relax_not_isInDualKinserClass_four {r : ℕ} (hr4 : 4 ≤ r) (hr : Even r)
    {H : Set (Fin r ⊕ Fin r)} (hH : (binarySpike r).IsCircuitHyperplane H) :
    ¬ ((binarySpike r).relax H).IsInDualKinserClass 4 := by
  rw [isInDualKinserClass_iff, hH.relax_dual, binarySpike_dual_eq_self hr]
  exact even_binarySpike_relax_not_isInKinserClass_four hr4 hr
    (binarySpike_dual_eq_self hr ▸ hH.compl_dual)

end BinarySpikeRelaxationIngleton

end Matroid
