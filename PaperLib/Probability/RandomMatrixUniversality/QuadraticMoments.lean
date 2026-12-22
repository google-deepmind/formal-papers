module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.Integration

/-!
# High-Moment Multilinear Inequalities and Flat Variance Stability

Provides two Stage-1 building blocks for the local semicircle law of generalized Wigner matrices:

1. **Graph Frobenius inequality and `L^{2q}` multilinear moment bounds**: for any loopless
   multigraph with minimum combined degree-and-weight count `≥ 2`, contracting nonnegative edge
   kernels and vertex vectors is bounded by the product of Frobenius and `ℓ²` norms. Expanding
   `2q`-th powers and factoring over independent centered variables yields `L^{2q}` moment bounds
   for linear forms, diagonal quadratic forms, off-diagonal quadratic forms, and bilinear forms
   in two independent random vectors.
2. **Flat variance matrix stability**: for any symmetric nonnegative variance matrix `S` satisfying
   `c₁ / N ≤ S i j ≤ c₂ / N` off-diagonal and `|∑ j, S i j - 1| ≤ c₃ / N`, `S` contracts zero-mean
   vectors in `ℓ^∞` by `1 - c₁ + (c₃ + 2 c₁) / N`, yielding deterministic entrywise and averaged
   stability bounds for the vector self-consistent semicircle equation.

## Main declarations

* `ProbabilityTheory.graphFrobenius_le`: vertex-elimination Frobenius bound for nonnegative
  edge-and-vertex contractions.
* `ProbabilityTheory.integral_norm_linearForm_pow_le`: `L^{2q}` moment bound for linear forms in
  independent centered variables.
* `ProbabilityTheory.bulk_int_norm_offDiagQuad_pow_le`: `L^{2q}` moment bound for off-diagonal
  quadratic forms in independent centered variables.
* `ProbabilityTheory.integral_norm_bilinearForm_pow_le`: `L^{2q}` moment bound for bilinear forms
  in two independent families of independent centered variables.
* `ProbabilityTheory.norm_flatVariance_mulVec_le`: `ℓ^∞` contraction of a flat variance matrix on
  zero-mean vectors.
* `ProbabilityTheory.vectorSemicircle_stability`: deterministic entrywise and averaged stability of
  the vector self-consistent semicircle equation.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Nonnegative multi-vector `ℓ²` bound and graph Frobenius inequality -/

section GraphFrobenius

private lemma sum_prod_list_le_prod_l2 {ι : Type*} [Fintype ι] :
    ∀ (L : List (ι → ℝ)), 2 ≤ L.length →
      (∀ f ∈ L, ∀ a, 0 ≤ f a) →
      ∑ a : ι, (L.map (fun f ↦ f a)).prod ≤
        (L.map (fun f ↦ Real.sqrt (∑ a : ι, f a ^ 2))).prod
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | [f, g], _, hnn => by
    have hf : ∀ a, 0 ≤ f a := hnn f (by simp)
    have hg : ∀ a, 0 ≤ g a := hnn g (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hsum_nn : 0 ≤ ∑ a : ι, f a * g a := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hf a) (hg a)
    have hsq1 : 0 ≤ ∑ a : ι, f a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    have hsq2 : 0 ≤ ∑ a : ι, g a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    rw [← Real.sqrt_mul hsq1]
    exact (Real.le_sqrt hsum_nn (mul_nonneg hsq1 hsq2)).mpr hcs
  | f :: g :: h :: rest, _, hnn => by
    have hf : ∀ a, 0 ≤ f a := hnn f (by simp)
    have htail_nn : ∀ u ∈ g :: h :: rest, ∀ a, 0 ≤ u a := fun u hu ↦ hnn u (by simp [hu])
    have ih := sum_prod_list_le_prod_l2 (g :: h :: rest) (by simp) htail_nn
    have hf_le (a : ι) : f a ≤ Real.sqrt (∑ b : ι, f b ^ 2) := by
      refine (Real.le_sqrt (hf a) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mpr ?_
      exact Finset.single_le_sum (f := fun b ↦ f b ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have hprod_nn (a : ι) : 0 ≤ ((g :: h :: rest).map (fun u ↦ u a)).prod :=
      List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        exact htail_nn u hu a
    simp only [List.map_cons, List.prod_cons]
    calc ∑ a : ι, f a * ((g :: h :: rest).map (fun u ↦ u a)).prod
        ≤ ∑ a : ι, Real.sqrt (∑ b : ι, f b ^ 2) *
            ((g :: h :: rest).map (fun u ↦ u a)).prod :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hf_le a) (hprod_nn a)
      _ = Real.sqrt (∑ b : ι, f b ^ 2) *
            ∑ a : ι, ((g :: h :: rest).map (fun u ↦ u a)).prod := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt (∑ b : ι, f b ^ 2) *
            ((g :: h :: rest).map (fun u ↦ Real.sqrt (∑ b : ι, u b ^ 2))).prod := by
          exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)

private lemma list_prod_partition_mul {α : Type*} (p : α → Bool) (L : List α) (g : α → ℝ) :
    (L.map g).prod =
      ((L.filter p).map g).prod * ((L.filter (fun x ↦ !p x)).map g).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp, ih] <;> ring

private lemma list_countP_partition {α : Type*} (p q : α → Bool) (L : List α) :
    L.countP q = (L.filter (fun x ↦ !p x)).countP q + (L.filter p).countP q := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih] <;> omega

private lemma graphFrobenius_aux {ι : Type*} [Fintype ι] :
    ∀ (n : ℕ) (V : Finset ℕ), V.card = n →
      ∀ (E : List (ℕ × ℕ × (ι → ι → ℝ))) (U : List (ℕ × (ι → ℝ))),
        (∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.1 ≠ e.2.1 ∧ ∀ a b, 0 ≤ e.2.2 a b) →
        (∀ u ∈ U, u.1 ∈ V ∧ ∀ a, 0 ≤ u.2 a) →
        (∀ v ∈ V,
          E.countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) +
            U.countP (fun u ↦ decide (u.1 = v)) ≥ 2) →
        ∑ x : {v // v ∈ V} → ι,
          (E.map fun e ↦
            if h1 : e.1 ∈ V then if h2 : e.2.1 ∈ V then e.2.2 (x ⟨e.1, h1⟩) (x ⟨e.2.1, h2⟩)
            else 0 else 0).prod *
          (U.map fun u ↦ if h1 : u.1 ∈ V then u.2 (x ⟨u.1, h1⟩) else 0).prod ≤
        (E.map fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)).prod *
          (U.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod
  | 0, V, hcard, E, U, hE, hU, _ => by
    have hV : V = ∅ := Finset.card_eq_zero.mp hcard
    subst hV
    have hEnil : E = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ by
      simpa using (hE e he).1
    have hUnil : U = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu ↦ by
      simpa using (hU u hu).1
    subst hEnil; subst hUnil
    simp
  | n + 1, V, hcard, E, U, hE, hU, hdeg => by
    classical
    obtain ⟨v, hv⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
    set V' : Finset ℕ := V.erase v
    have hcard' : V'.card = n := by rw [Finset.card_erase_of_mem hv, hcard]; omega
    let incV : (ℕ × ℕ × (ι → ι → ℝ)) → Bool := fun e ↦ decide (e.1 = v ∨ e.2.1 = v)
    let atV : (ℕ × (ι → ℝ)) → Bool := fun u ↦ decide (u.1 = v)
    let Ev := E.filter incV
    let E' := E.filter (fun e ↦ !incV e)
    let Uv := U.filter atV
    let U' := U.filter (fun u ↦ !atV u)
    let edgeToVec : (ℕ × ℕ × (ι → ι → ℝ)) → (ℕ × (ι → ℝ)) := fun e ↦
      if e.1 = v then (e.2.1, fun b ↦ Real.sqrt (∑ a : ι, e.2.2 a b ^ 2))
      else (e.1, fun a ↦ Real.sqrt (∑ b : ι, e.2.2 a b ^ 2))
    let Unew := U' ++ Ev.map edgeToVec
    have hE' : ∀ e ∈ E', e.1 ∈ V' ∧ e.2.1 ∈ V' ∧ e.1 ≠ e.2.1 ∧ ∀ a b, 0 ≤ e.2.2 a b := by
      intro e he
      have ⟨heE, hnot⟩ := List.mem_filter.mp he
      have hne : e.1 ≠ v ∧ e.2.1 ≠ v := by simpa [incV] using hnot
      have ⟨h1, h2, h12, hnn⟩ := hE e heE
      exact ⟨Finset.mem_erase.mpr ⟨hne.1, h1⟩, Finset.mem_erase.mpr ⟨hne.2, h2⟩, h12, hnn⟩
    have hUnew : ∀ u ∈ Unew, u.1 ∈ V' ∧ ∀ a, 0 ≤ u.2 a := by
      intro u hu
      rcases List.mem_append.mp hu with hu' | huE
      · have ⟨huU, hnot⟩ := List.mem_filter.mp hu'
        have hne : u.1 ≠ v := by simpa [atV] using hnot
        have ⟨h1, hnn⟩ := hU u huU
        exact ⟨Finset.mem_erase.mpr ⟨hne, h1⟩, hnn⟩
      · rcases List.mem_map.mp huE with ⟨e, hev, rfl⟩
        have ⟨heE, hv_inc⟩ := List.mem_filter.mp hev
        have ⟨h1, h2, h12, _⟩ := hE e heE
        have hor : e.1 = v ∨ e.2.1 = v := by simpa [incV] using hv_inc
        dsimp only [edgeToVec]
        split_ifs with h1v
        · exact ⟨Finset.mem_erase.mpr ⟨by omega, h2⟩, fun _ ↦ Real.sqrt_nonneg _⟩
        · exact ⟨Finset.mem_erase.mpr ⟨h1v, h1⟩, fun _ ↦ Real.sqrt_nonneg _⟩
    have hdeg' : ∀ w ∈ V',
        E'.countP (fun e ↦ decide (e.1 = w ∨ e.2.1 = w)) +
          Unew.countP (fun u ↦ decide (u.1 = w)) ≥ 2 := by
      intro w hw
      have ⟨hwv, hwV⟩ := Finset.mem_erase.mp hw
      have hE_split : E.countP (fun e ↦ decide (e.1 = w ∨ e.2.1 = w)) =
          E'.countP (fun e ↦ decide (e.1 = w ∨ e.2.1 = w)) +
          Ev.countP (fun e ↦ decide (e.1 = w ∨ e.2.1 = w)) :=
        list_countP_partition incV (fun e ↦ decide (e.1 = w ∨ e.2.1 = w)) E
      have hEv_map : (Ev.map edgeToVec).countP (fun u ↦ decide (u.1 = w)) =
          Ev.countP (fun e ↦ decide (e.1 = w ∨ e.2.1 = w)) := by
        rw [List.countP_map]
        refine List.countP_congr fun e hev ↦ ?_
        have ⟨heE, hv_inc⟩ := List.mem_filter.mp hev
        have hor : e.1 = v ∨ e.2.1 = v := by simpa [incV] using hv_inc
        dsimp only [Function.comp_def, edgeToVec]
        split_ifs with h1v
        · rcases eq_or_ne e.2.1 w with h2w | h2w <;> simp [h1v, h2w, hwv.symm]
        · have h2v : e.2.1 = v := hor.resolve_left h1v
          rcases eq_or_ne e.1 w with h1w | h1w <;> simp [h2v, h1w, hwv.symm]
      have hU_eq : U'.countP (fun u ↦ decide (u.1 = w)) =
          U.countP (fun u ↦ decide (u.1 = w)) := by
        have hpart := list_countP_partition atV (fun u ↦ decide (u.1 = w)) U
        have hzero : Uv.countP (fun u ↦ decide (u.1 = w)) = 0 := by
          rw [List.countP_eq_zero]
          intro u hu
          have huv : u.1 = v := by simpa [atV] using (List.mem_filter.mp hu).2
          simp [huv, hwv.symm]
        change U'.countP (fun u ↦ decide (u.1 = w)) = _
        have : U.countP (fun u ↦ decide (u.1 = w)) =
            U'.countP (fun u ↦ decide (u.1 = w)) + Uv.countP (fun u ↦ decide (u.1 = w)) := hpart
        omega
      have htot := hdeg w hwV
      rw [List.countP_append, hU_eq, hEv_map]
      omega
    let splitEquiv : ({w // w ∈ V} → ι) ≃ ι × ({w // w ∈ V'} → ι) :=
      { toFun := fun x ↦ (x ⟨v, hv⟩, fun w ↦ x ⟨w.val, Finset.mem_of_mem_erase w.property⟩)
        invFun := fun p w ↦ if h : w.val =
            v then p.1 else p.2 ⟨w.val, Finset.mem_erase.mpr ⟨h, w.property⟩⟩
        left_inv := fun x ↦ by
          funext w; dsimp only; split_ifs with h
          · exact congrArg x (Subtype.ext h.symm)
          · rfl
        right_inv := fun ⟨a, y⟩ ↦ by
          ext
          · simp
          · rename_i w; simp [Finset.ne_of_mem_erase w.property] }
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type_right]
    have hinner (y : {w // w ∈ V'} → ι) :
        ∑ a : ι,
          (E.map fun e ↦ if h1 : e.1 ∈ V then if h2 : e.2.1 ∈ V then
            e.2.2 (splitEquiv.symm (a, y) ⟨e.1, h1⟩) (splitEquiv.symm (a, y) ⟨e.2.1, h2⟩)
            else 0 else 0).prod *
          (U.map fun u ↦ if h1 : u.1 ∈ V then
            u.2 (splitEquiv.symm (a, y) ⟨u.1, h1⟩) else 0).prod ≤
        ((E'.map fun e ↦ if h1 : e.1 ∈ V' then if h2 : e.2.1 ∈ V' then
            e.2.2 (y ⟨e.1, h1⟩) (y ⟨e.2.1, h2⟩) else 0 else 0).prod *
          (Unew.map fun u ↦ if h1 : u.1 ∈ V' then u.2 (y ⟨u.1, h1⟩) else 0).prod) *
        (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod := by
      let fE (a : ι) (e : ℕ × ℕ × (ι → ι → ℝ)) : ℝ :=
        if h1 : e.1 ∈ V then if h2 : e.2.1 ∈ V then
          e.2.2 (splitEquiv.symm (a, y) ⟨e.1, h1⟩) (splitEquiv.symm (a, y) ⟨e.2.1, h2⟩)
        else 0 else 0
      let fU (a : ι) (u : ℕ × (ι → ℝ)) : ℝ :=
        if h1 : u.1 ∈ V then u.2 (splitEquiv.symm (a, y) ⟨u.1, h1⟩) else 0
      let cE' : ℝ := (E'.map fun e ↦ if h1 : e.1 ∈ V' then if h2 : e.2.1 ∈ V' then
        e.2.2 (y ⟨e.1, h1⟩) (y ⟨e.2.1, h2⟩) else 0 else 0).prod
      let cU' : ℝ := (U'.map fun u ↦ if h1 : u.1 ∈ V' then u.2 (y ⟨u.1, h1⟩) else 0).prod
      have hcE'_nn : 0 ≤ cE' := List.prod_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
        have ⟨h1, h2, _, hnn⟩ := hE' e he
        simp only [h1, h2, ↓reduceDIte]; exact hnn _ _
      have hcU'_nn : 0 ≤ cU' := List.prod_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨u, hu, rfl⟩
        have ⟨huU, _⟩ := List.mem_filter.mp hu
        split_ifs
        · exact (hU u huU).2 _
        · exact le_rfl
      have hfactor (a : ι) :
          (E.map (fE a)).prod * (U.map (fU a)).prod =
            (cE' * cU') * ((Ev.map (fE a)).prod * (Uv.map (fU a)).prod) := by
        rw [list_prod_partition_mul incV E (fE a), list_prod_partition_mul atV U (fU a)]
        have hE'_eq : (E'.map (fE a)).prod = cE' := by
          congr 1; refine List.map_congr_left fun e he ↦ ?_
          have ⟨h1', h2', _, _⟩ := hE' e he
          have h1V := Finset.mem_of_mem_erase h1'
          have h2V := Finset.mem_of_mem_erase h2'
          have h1ne := Finset.ne_of_mem_erase h1'
          have h2ne := Finset.ne_of_mem_erase h2'
          simp [fE, splitEquiv, h1', h2', h1V, h2V, h1ne, h2ne]
        have hU'_eq : (U'.map (fU a)).prod = cU' := by
          congr 1; refine List.map_congr_left fun u hu ↦ ?_
          have ⟨huU, hnot⟩ := List.mem_filter.mp hu
          have hne : u.1 ≠ v := by simpa [atV] using hnot
          have h1V := (hU u huU).1
          have h1' : u.1 ∈ V' := Finset.mem_erase.mpr ⟨hne, h1V⟩
          simp [fU, splitEquiv, h1', h1V, hne]
        rw [hE'_eq, hU'_eq]; ring
      change ∑ a : ι, (E.map (fE a)).prod * (U.map (fU a)).prod ≤ _
      simp_rw [hfactor, ← Finset.mul_sum]
      let vecE : (ℕ × ℕ × (ι → ι → ℝ)) → (ι → ℝ) := fun e a ↦ fE a e
      let vecU : (ℕ × (ι → ℝ)) → (ι → ℝ) := fun u a ↦ fU a u
      let L : List (ι → ℝ) := Ev.map vecE ++ Uv.map vecU
      have hL_len : 2 ≤ L.length := by
        simp only [L, List.length_append, List.length_map, Ev, Uv, ← List.countP_eq_length_filter]
        exact hdeg v hv
      have hL_nn : ∀ g ∈ L, ∀ a, 0 ≤ g a := by
        intro g hg a
        rcases List.mem_append.mp hg with hgE | hgU
        · rcases List.mem_map.mp hgE with ⟨e, hev, rfl⟩
          have heE := (List.mem_filter.mp hev).1
          dsimp only [vecE, fE]
          split_ifs <;> first | exact (hE e heE).2.2.2 _ _ | exact le_rfl
        · rcases List.mem_map.mp hgU with ⟨u, huv, rfl⟩
          have huU := (List.mem_filter.mp huv).1
          dsimp only [vecU, fU]; split_ifs
          · exact (hU u huU).2 _
          · exact le_rfl
      have hsum_eq : ∑ a : ι, (Ev.map (fE a)).prod * (Uv.map (fU a)).prod =
          ∑ a : ι, (L.map (fun g ↦ g a)).prod := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [L, List.map_append, List.prod_append, List.map_map]; rfl
      have hL_bound := sum_prod_list_le_prod_l2 L hL_len hL_nn
      have hEv_l2 : (Ev.map fun e ↦ Real.sqrt (∑ a : ι, vecE e a ^ 2)).prod =
          ((Ev.map edgeToVec).map fun u ↦ if h1 : u.1 ∈ V' then u.2 (y ⟨u.1, h1⟩) else 0).prod := by
        rw [List.map_map]; congr 1
        refine List.map_congr_left fun e hev ↦ ?_
        have ⟨heE, hv_inc⟩ := List.mem_filter.mp hev
        have ⟨h1V, h2V, h12, _⟩ := hE e heE
        have hor : e.1 = v ∨ e.2.1 = v := by simpa [incV] using hv_inc
        dsimp only [Function.comp_def, edgeToVec, vecE, fE]
        by_cases h1v : e.1 = v
        · have h2ne : e.2.1 ≠ v := by omega
          have h2' : e.2.1 ∈ V' := Finset.mem_erase.mpr ⟨h2ne, h2V⟩
          simp only [h1v, h2', ↓reduceIte, ↓reduceDIte]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [hv, h2V, splitEquiv, h2ne]
        · have h2v : e.2.1 = v := hor.resolve_left h1v
          have h1' : e.1 ∈ V' := Finset.mem_erase.mpr ⟨h1v, h1V⟩
          simp only [h1v, h1', ↓reduceIte, ↓reduceDIte]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [h1V, h2v, hv, splitEquiv, h1v]
      have hUv_l2 : (Uv.map fun u ↦ Real.sqrt (∑ a : ι, vecU u a ^ 2)).prod =
          (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod := by
        congr 1; refine List.map_congr_left fun u huv ↦ ?_
        have ⟨huU, hv_at⟩ := List.mem_filter.mp huv
        have h1v : u.1 = v := by simpa [atV] using hv_at
        rw [show (fun a ↦ vecU u a ^ 2) = fun a ↦ u.2 a ^ 2 from funext fun a ↦ by
          simp [vecU, fU, splitEquiv, h1v, hv]]
      rw [hsum_eq]
      calc (cE' * cU') * ∑ a : ι, (L.map fun g ↦ g a).prod
          ≤ (cE' * cU') * (L.map fun g ↦ Real.sqrt (∑ a : ι, g a ^ 2)).prod :=
            mul_le_mul_of_nonneg_left hL_bound (mul_nonneg hcE'_nn hcU'_nn)
        _ = (cE' * (cU' * ((Ev.map edgeToVec).map fun u ↦
              if h1 : u.1 ∈ V' then u.2 (y ⟨u.1, h1⟩) else 0).prod)) *
            (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod := by
          have hL_prod : (L.map fun g ↦ Real.sqrt (∑ a : ι, g a ^ 2)).prod =
              (Ev.map fun e ↦ Real.sqrt (∑ a : ι, vecE e a ^ 2)).prod *
                (Uv.map fun u ↦ Real.sqrt (∑ a : ι, vecU u a ^ 2)).prod := by
            simp only [L, List.map_append, List.prod_append, List.map_map]; rfl
          rw [hL_prod, hEv_l2, hUv_l2]; ring
        _ = (cE' * (Unew.map fun u ↦ if h1 : u.1 ∈ V' then u.2 (y ⟨u.1, h1⟩) else 0).prod) *
            (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod := by
          simp only [Unew, List.map_append, List.prod_append, cU']
    have hUv_prod_nn : 0 ≤ (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod :=
      List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact Real.sqrt_nonneg _
    have ih := graphFrobenius_aux n V' hcard' E' Unew hE' hUnew hdeg'
    have hEv_frob : ((Ev.map edgeToVec).map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod =
        (Ev.map fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)).prod := by
      rw [List.map_map]; congr 1
      refine List.map_congr_left fun e _ ↦ ?_
      dsimp only [Function.comp_def, edgeToVec]
      split_ifs
      · congr 1
        simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_comm
      · congr 1
        simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ y : {w // w ∈ V'} → ι, ∑ a : ι, _
        ≤ ∑ y : {w // w ∈ V'} → ι,
            ((E'.map fun e ↦ if h1 : e.1 ∈ V' then if h2 : e.2.1 ∈ V' then
                e.2.2 (y ⟨e.1, h1⟩) (y ⟨e.2.1, h2⟩) else 0 else 0).prod *
              (Unew.map fun u ↦ if h1 : u.1 ∈ V' then u.2 (y ⟨u.1, h1⟩) else 0).prod) *
            (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod :=
          Finset.sum_le_sum fun y _ ↦ hinner y
      _ = (∑ y : {w // w ∈ V'} → ι,
            (E'.map fun e ↦ if h1 : e.1 ∈ V' then if h2 : e.2.1 ∈ V' then
                e.2.2 (y ⟨e.1, h1⟩) (y ⟨e.2.1, h2⟩) else 0 else 0).prod *
              (Unew.map fun u ↦ if h1 : u.1 ∈ V' then u.2 (y ⟨u.1, h1⟩) else 0).prod) *
            (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod := by
          rw [← Finset.sum_mul]
      _ ≤ ((E'.map fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)).prod *
            (Unew.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod) *
            (Uv.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod :=
          mul_le_mul_of_nonneg_right ih hUv_prod_nn
      _ = (E.map fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)).prod *
            (U.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod := by
          rw [list_prod_partition_mul incV E (fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)),
            list_prod_partition_mul atV U (fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2))]
          simp only [Unew, List.map_append, List.prod_append, hEv_frob, E', Ev, U', Uv]
          ring

/-- **Graph Frobenius contraction inequality.** For any finite loopless multigraph on `V ⊆ ℕ` with
nonnegative edge kernels `E` and nonnegative vertex weights `U` such that every vertex `v ∈ V` has
combined incident-edge and vertex-weight count at least `2`, the sum over assignments `V → ι` is
bounded by the product of edge Frobenius norms and vertex `ℓ²` norms. -/
theorem graphFrobenius_le {ι : Type*} [Fintype ι] (V : Finset ℕ)
    (E : List (ℕ × ℕ × (ι → ι → ℝ))) (U : List (ℕ × (ι → ℝ)))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.1 ≠ e.2.1 ∧ ∀ a b, 0 ≤ e.2.2 a b)
    (hU : ∀ u ∈ U, u.1 ∈ V ∧ ∀ a, 0 ≤ u.2 a)
    (hdeg : ∀ v ∈ V,
      E.countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) +
        U.countP (fun u ↦ decide (u.1 = v)) ≥ 2) :
    ∑ x : {v // v ∈ V} → ι,
      (E.map fun e ↦
        if h1 : e.1 ∈ V then if h2 : e.2.1 ∈ V then e.2.2 (x ⟨e.1, h1⟩) (x ⟨e.2.1, h2⟩)
        else 0 else 0).prod *
      (U.map fun u ↦ if h1 : u.1 ∈ V then u.2 (x ⟨u.1, h1⟩) else 0).prod ≤
    (E.map fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)).prod *
      (U.map fun u ↦ Real.sqrt (∑ a : ι, u.2 a ^ 2)).prod :=
  graphFrobenius_aux V.card V rfl E U hE hU hdeg

end GraphFrobenius

/-! ### High-moment (`L^{2q}`) inequalities for linear, quadratic, and bilinear forms -/

section HighMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma prod_norm_le_sum_norm_pow {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℂ) :
    ‖∏ r : Fin k, z r‖ ≤ ∑ r : Fin k, ‖z r‖ ^ k := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hne (fun r : Fin k ↦ ‖z r‖)
  rw [norm_prod]
  calc ∏ r : Fin k, ‖z r‖
      ≤ ∏ _r : Fin k, ‖z r₀‖ := by
        gcongr with r
        rw [← hr₀]; exact Finset.le_sup' (fun s : Fin k ↦ ‖z s‖) (Finset.mem_univ r)
    _ = ‖z r₀‖ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ r : Fin k, ‖z r‖ ^ k :=
        Finset.single_le_sum (f := fun r ↦ ‖z r‖ ^ k) (fun _ _ ↦ by positivity) (Finset.mem_univ r₀)

private lemma integrable_prod_fin {k : ℕ} (hk : 1 ≤ k) {g : Fin k → Ω → ℂ}
    (hg : ∀ r, MemLp (g r) k P) :
    Integrable (fun ω ↦ ∏ r : Fin k, g r ω) P := by
  have hsum : Integrable (fun ω ↦ ∑ r : Fin k, ‖g r ω‖ ^ k) P :=
    integrable_finsetSum Finset.univ fun r _ ↦ (hg r).integrable_norm_pow (by omega)
  refine hsum.mono' (Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦
    (hg r).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  exact prod_norm_le_sum_norm_pow hk (fun r ↦ g r ω)

private lemma norm_integral_prod_fin_le {k : ℕ} (hk : 1 ≤ k) {g : Fin k → Ω → ℂ}
    (hg : ∀ r, MemLp (g r) k P) {M : ℝ} (hM : ∀ r, ∫ ω, ‖g r ω‖ ^ k ∂P ≤ M) :
    ‖∫ ω, ∏ r : Fin k, g r ω ∂P‖ ≤ (k : ℝ) * M := by
  have hsum : Integrable (fun ω ↦ ∑ r : Fin k, ‖g r ω‖ ^ k) P :=
    integrable_finsetSum Finset.univ fun r _ ↦ (hg r).integrable_norm_pow (by omega)
  calc ‖∫ ω, ∏ r : Fin k, g r ω ∂P‖
      ≤ ∫ ω, ‖∏ r : Fin k, g r ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ∑ r : Fin k, ‖g r ω‖ ^ k ∂P :=
        integral_mono (integrable_prod_fin hk hg).norm hsum fun ω ↦
          prod_norm_le_sum_norm_pow hk (fun r ↦ g r ω)
    _ = ∑ r : Fin k, ∫ ω, ‖g r ω‖ ^ k ∂P :=
        integral_finsetSum Finset.univ fun r _ ↦ (hg r).integrable_norm_pow (by omega)
    _ ≤ ∑ _r : Fin k, M := Finset.sum_le_sum fun r _ ↦ hM r
    _ = (k : ℝ) * M := by simp

private lemma integral_prod_fin_eq_zero_of_singleton {ι : Type*} {k : ℕ}
    {ξ : ι → Ω → ℂ} (hindep : iIndepFun ξ P)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hLp : ∀ i, MemLp (ξ i) k P)
    (f : Fin k → ι) (c : Fin k → Bool)
    (r₀ : Fin k) (hsing : ∀ r, r ≠ r₀ → f r ≠ f r₀) :
    ∫ ω, (∏ r : Fin k, if c r then star (ξ (f r) ω) else ξ (f r) ω) ∂P = 0 := by
  classical
  let g (r : Fin k) (ω : Ω) : ℂ := if c r then star (ξ (f r) ω) else ξ (f r) ω
  have hgaesm (r : Fin k) : AEStronglyMeasurable (g r) P := by
    dsimp only [g]; split_ifs
    · exact (hLp (f r)).star.aestronglyMeasurable
    · exact (hLp (f r)).aestronglyMeasurable
  have hg0 : ∫ ω, g r₀ ω ∂P = 0 := by
    dsimp only [g]; split_ifs
    · simpa [Complex.star_def, hmean (f r₀)] using integral_conj (f := ξ (f r₀)) (μ := P)
    · exact hmean (f r₀)
  let S : Finset ι := (Finset.univ.erase r₀).image f
  have hdisj : Disjoint S {f r₀} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨r, hr, hfr⟩
    exact hsing r (Finset.ne_of_mem_erase hr) hfr
  have hind_set := hindep.indepFun_finset₀ S {f r₀} hdisj
    fun a ↦ (hLp a).aestronglyMeasurable.aemeasurable
  let φ : (S → ℂ) → ℂ := fun u ↦
    ∏ r ∈ Finset.univ.erase r₀,
      if h : f r ∈ S then (if c r then star (u ⟨f r, h⟩) else u ⟨f r, h⟩) else 1
  let ψ : (({f r₀} : Finset ι) → ℂ) → ℂ := fun u ↦
    if c r₀ then star (u ⟨f r₀, Finset.mem_singleton_self _⟩)
    else u ⟨f r₀, Finset.mem_singleton_self _⟩
  have hφ_meas : Measurable φ := by
    refine Finset.measurable_prod _ fun r _ ↦ ?_
    split_ifs
    · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
    · exact measurable_pi_apply _
    · exact measurable_const
  have hψ_meas : Measurable ψ := by
    dsimp only [ψ]; split_ifs
    · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
    · exact measurable_pi_apply _
  have hind_prod : IndepFun (fun ω ↦ ∏ r ∈ Finset.univ.erase r₀, g r ω) (g r₀) P := by
    have hcomp := hind_set.comp hφ_meas hψ_meas
    refine hcomp.congr (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ rfl)
    dsimp only [Function.comp_def, φ]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hmem : f r ∈ S := Finset.mem_image_of_mem f hr
    simp [hmem, g]
  have hsplit : (fun ω ↦ ∏ r : Fin k, g r ω) =
      fun ω ↦ (∏ r ∈ Finset.univ.erase r₀, g r ω) * g r₀ ω := by
    funext ω
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ g r ω) (Finset.mem_univ r₀), mul_comm]
  change ∫ ω, (∏ r : Fin k, g r ω) ∂P = 0
  rw [hsplit, hind_prod.integral_fun_mul_eq_mul_integral
    (Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ hgaesm r) (hgaesm r₀), hg0, mul_zero]

private lemma norm_pow_two_mul_eq_prod {q : ℕ} (z : ℂ) :
    ((‖z‖ ^ (2 * q) : ℝ) : ℂ) =
      ∏ r : Fin (2 * q), if r.val < q then z else conj z := by
  let f₁ : Fin q ↪ Fin (2 * q) :=
    ⟨fun r ↦ ⟨r.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f₂ : Fin q ↪ Fin (2 * q) :=
    ⟨fun r ↦ ⟨q + r.val, by omega⟩,
      fun a b h ↦ Fin.ext (by have hv : q + a.val = q + b.val := congrArg Fin.val h; omega)⟩
  have hlt : Finset.univ.filter (fun r : Fin (2 * q) ↦ r.val < q) =
      (Finset.univ : Finset (Fin q)).map f₁ := by
    ext ⟨r, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f₁]
    exact ⟨fun h ↦ ⟨⟨r, h⟩, rfl⟩,
      fun ⟨s, hs⟩ ↦ by have hv : s.val = r := congrArg Fin.val hs; omega⟩
  have hge : Finset.univ.filter (fun r : Fin (2 * q) ↦ ¬ r.val < q) =
      (Finset.univ : Finset (Fin q)).map f₂ := by
    ext ⟨r, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_map, f₂]
    exact ⟨fun h ↦ ⟨⟨r - q, by omega⟩, Fin.ext (by change q + (r - q) = r; omega)⟩,
      fun ⟨s, hs⟩ ↦ by have hv : q + s.val = r := congrArg Fin.val hs; omega⟩
  rw [Finset.prod_ite, hlt, hge, Finset.prod_const, Finset.prod_const, Finset.card_map,
    Finset.card_map, Finset.card_univ, Fintype.card_fin, ← mul_pow, Complex.mul_conj',
    pow_mul, Complex.ofReal_pow, Complex.ofReal_pow]

private def canonicalKernel {k : ℕ} {ι : Type*} [DecidableEq ι] (f : Fin k → ι) (r : Fin k) :
    Fin k :=
  (Finset.univ.filter fun s : Fin k ↦ f s = f r).min' ⟨r, by simp⟩

private lemma canonicalKernel_eq_iff {k : ℕ} {ι : Type*} [DecidableEq ι] (f : Fin k → ι)
    (r s : Fin k) : canonicalKernel f r = canonicalKernel f s ↔ f r = f s := by
  constructor
  · intro h
    have h1 : f (canonicalKernel f r) = f r := by
      simpa [canonicalKernel] using
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun t : Fin k ↦ f t = f r)
          ⟨r, by simp⟩)).2
    have h2 : f (canonicalKernel f s) = f s := by
      simpa [canonicalKernel] using
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun t : Fin k ↦ f t = f s)
          ⟨s, by simp⟩)).2
    rw [← h1, ← h2, h]
  · intro h
    simp only [canonicalKernel, h]

/-- **`L^{2q}` moment bound for linear forms in independent centered variables.** -/
theorem integral_norm_linearForm_pow_le {ι : Type*} [Fintype ι]
    {q : ℕ} (hq : 1 ≤ q) (a : ι → ℂ) {ξ : ι → Ω → ℂ}
    (hindep : iIndepFun ξ P) (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (hLp : ∀ i, MemLp (ξ i) (2 * q) P) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ i, ∫ ω, ‖ξ i ω‖ ^ (2 * q) ∂P ≤ M) :
    ∫ ω, ‖∑ i : ι, a i * ξ i ω‖ ^ (2 * q) ∂P ≤
      (2 * q : ℝ) * M * ((2 * q : ℝ) ^ (2 * q)) * (∑ i : ι, ‖a i‖ ^ 2) ^ q := by
  classical
  set k : ℕ := 2 * q
  have hk : 1 ≤ k := by omega
  have hLp' : ∀ i, MemLp (ξ i) (k : ℝ≥0∞) P := fun i ↦ by simpa [k] using hLp i
  let c (r : Fin k) (i : ι) : ℂ := if r.val < q then a i else conj (a i)
  let g (r : Fin k) (i : ι) (ω : Ω) : ℂ := if r.val < q then ξ i ω else star (ξ i ω)
  have hexpand (ω : Ω) :
      ((‖∑ i : ι, a i * ξ i ω‖ ^ k : ℝ) : ℂ) =
        ∑ f : Fin k → ι, (∏ r : Fin k, c r (f r)) * (∏ r : Fin k, g r (f r) ω) := by
    rw [norm_pow_two_mul_eq_prod]
    have hfactor : ∀ r : Fin k,
        (if r.val < q then ∑ i : ι, a i * ξ i ω else conj (∑ i : ι, a i * ξ i ω)) =
          ∑ i : ι, c r i * g r i ω := fun r ↦ by
      split_ifs with hr
      · simp [c, g, hr]
      · simp [c, g, hr, map_sum, map_mul]
    simp_rw [hfactor, Fintype.prod_sum, Finset.prod_mul_distrib]
    rfl
  have hint (f : Fin k → ι) :
      Integrable (fun ω ↦ (∏ r : Fin k, c r (f r)) * (∏ r : Fin k, g r (f r) ω)) P := by
    refine (integrable_prod_fin hk (g := fun r ω ↦ g r (f r) ω) fun r ↦ ?_).const_mul _
    dsimp only [g]; split_ifs
    · exact hLp' (f r)
    · exact (hLp' (f r)).star
  have hcomplex : ((∫ ω, ‖∑ i : ι, a i * ξ i ω‖ ^ k ∂P : ℝ) : ℂ) =
      ∑ f : Fin k → ι, (∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P := by
    rw [← integral_complex_ofReal]
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ fun f _ ↦ hint f]
    exact Finset.sum_congr rfl fun f _ ↦ integral_const_mul _ _
  have hreal_eq : ∫ ω, ‖∑ i : ι, a i * ξ i ω‖ ^ k ∂P =
      ‖∑ f : Fin k → ι, (∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P‖ := by
    have := congrArg norm hcomplex
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at this
    exact this
  rw [hreal_eq]
  let Good : Finset (Fin k → ι) := Finset.univ.filter fun f ↦ ∀ r : Fin k, ∃ s, s ≠ r ∧ f s = f r
  have hvanish : ∀ f : Fin k → ι, f ∉ Good →
      (∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P = 0 := by
    intro f hf
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists,
      not_and] at hf
    obtain ⟨r₀, hr₀⟩ := hf
    have h0 := integral_prod_fin_eq_zero_of_singleton hindep hmean hLp' f
      (fun r ↦ decide (¬ r.val < q)) r₀ hr₀
    have hgeq : (fun ω ↦ ∏ r : Fin k, g r (f r) ω) =
        fun ω ↦ ∏ r : Fin k, if decide (¬ r.val < q) then star (ξ (f r) ω) else ξ (f r) ω := by
      funext ω; refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [g]; by_cases hr : r.val < q <;> simp [hr]
    rw [hgeq, h0, mul_zero]
  have hsum_good :
      ∑ f : Fin k → ι, (∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P =
        ∑ f ∈ Good, (∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P :=
    (Finset.sum_subset (Finset.subset_univ Good) fun f _ hf ↦ hvanish f hf).symm
  rw [hsum_good]
  have hterm_le (f : Fin k → ι) :
      ‖(∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P‖ ≤
        ((k : ℝ) * M) * ∏ r : Fin k, ‖a (f r)‖ := by
    rw [norm_mul, norm_prod, mul_comm]
    have hc_norm : ∏ r : Fin k, ‖c r (f r)‖ = ∏ r : Fin k, ‖a (f r)‖ :=
      Finset.prod_congr rfl fun r _ ↦ by dsimp only [c]; split_ifs <;> simp
    rw [hc_norm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    refine norm_integral_prod_fin_le hk (g := fun r ω ↦ g r (f r) ω) (fun r ↦ ?_) (fun r ↦ ?_)
    · dsimp only [g]; split_ifs
      · exact hLp' (f r)
      · exact (hLp' (f r)).star
    · have hnorm_g : (fun ω ↦ ‖g r (f r) ω‖ ^ k) = fun ω ↦ ‖ξ (f r) ω‖ ^ k := by
        funext ω; dsimp only [g]; split_ifs <;> simp
      rw [hnorm_g]; exact hM (f r)
  let ValidP : Finset (Fin k → Fin k) :=
    Finset.univ.filter fun p ↦ ∀ r : Fin k, 2 ≤ (Finset.univ.filter fun s ↦ p s = p r).card
  have hmaps : ∀ f ∈ Good, canonicalKernel f ∈ ValidP := by
    intro f hf
    have hfg := (Finset.mem_filter.mp hf).2
    simp only [ValidP, Finset.mem_filter, Finset.mem_univ, true_and]
    intro r
    obtain ⟨s, hsr, hfs⟩ := hfg r
    have hr_mem : r ∈ Finset.univ.filter fun t ↦ canonicalKernel f t = canonicalKernel f r := by
      simp
    have hs_mem : s ∈ Finset.univ.filter fun t ↦ canonicalKernel f t = canonicalKernel f r := by
      simp [(canonicalKernel_eq_iff f s r).mpr hfs]
    exact Finset.one_lt_card.mpr ⟨r, hr_mem, s, hs_mem, hsr.symm⟩
  have hfiber_le (p : Fin k → Fin k) (hp : p ∈ ValidP) :
      ∑ f ∈ Good.filter (fun f ↦ canonicalKernel f = p), (∏ r : Fin k, ‖a (f r)‖) ≤
        (∑ i : ι, ‖a i‖ ^ 2) ^ q := by
    set V : Finset ℕ := Finset.univ.image fun r : Fin k ↦ (p r).val
    let U : List (ℕ × (ι → ℝ)) := (List.finRange k).map fun r ↦ ((p r).val, fun i ↦ ‖a i‖)
    have hU : ∀ u ∈ U, u.1 ∈ V ∧ ∀ i, 0 ≤ u.2 i := by
      intro u hu
      rcases List.mem_map.mp hu with ⟨r, _, rfl⟩
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), fun _ ↦ norm_nonneg _⟩
    have hdeg : ∀ v ∈ V,
        ([] : List (ℕ × ℕ × (ι → ι → ℝ))).countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) +
          U.countP (fun u ↦ decide (u.1 = v)) ≥ 2 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
      simp only [List.countP_nil, zero_add, U, List.countP_map]
      have hcnt : (List.finRange k).countP (fun s : Fin k ↦ decide ((p s).val = (p r).val)) =
          (Finset.univ.filter fun s : Fin k ↦ p s = p r).card := by
        rw [List.countP_eq_length_filter]
        have hnd :
            ((List.finRange k).filter fun s : Fin k ↦ decide ((p s).val = (p r).val)).Nodup :=
          (List.nodup_finRange k).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext s; simp [Fin.ext_iff]
      have hcomp : ((fun u : ℕ × (ι → ℝ) ↦ decide (u.1 = (p r).val)) ∘
          fun s : Fin k ↦ ((p s).val, fun i ↦ ‖a i‖)) =
          fun s : Fin k ↦ decide ((p s).val = (p r).val) := rfl
      rw [hcomp, hcnt]
      exact (Finset.mem_filter.mp hp).2 r
    have hgf := graphFrobenius_le V [] U (by simp) hU hdeg
    simp only [List.map_nil, List.prod_nil, one_mul] at hgf
    let toAssign (f : Fin k → ι) (v : {v // v ∈ V}) : ι :=
      f (Classical.choose (Finset.mem_image.mp v.property))
    have hinj : Set.InjOn toAssign (Good.filter fun f ↦ canonicalKernel f = p) := by
      intro f₁ hf₁ f₂ hf₂ heq
      have hp1 : canonicalKernel f₁ = p := (Finset.mem_filter.mp hf₁).2
      have hp2 : canonicalKernel f₂ = p := (Finset.mem_filter.mp hf₂).2
      funext r
      have hv : (p r).val ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ r)
      have hval := congrFun heq ⟨(p r).val, hv⟩
      set s := Classical.choose (Finset.mem_image.mp hv)
      have hs : (p s).val = (p r).val := (Classical.choose_spec (Finset.mem_image.mp hv)).2
      have hps : p s = p r := Fin.ext hs
      have h1 : f₁ s = f₁ r := (canonicalKernel_eq_iff f₁ s r).mp (by rw [hp1, hps])
      have h2 : f₂ s = f₂ r := (canonicalKernel_eq_iff f₂ s r).mp (by rw [hp2, hps])
      exact h1.symm.trans (hval.trans h2)
    have hterm_eq : ∀ f ∈ Good.filter (fun f ↦ canonicalKernel f = p),
        (∏ r : Fin k, ‖a (f r)‖) =
          (U.map fun u ↦ if h1 : u.1 ∈ V then u.2 (toAssign f ⟨u.1, h1⟩) else 0).prod := by
      intro f hf
      have hp_eq : canonicalKernel f = p := (Finset.mem_filter.mp hf).2
      simp only [U, List.map_map]
      rw [← Fin.prod_univ_def]
      congr 1; funext r
      have hv : (p r).val ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ r)
      have hps : p (Classical.choose (Finset.mem_image.mp hv)) = p r :=
        Fin.ext (Classical.choose_spec (Finset.mem_image.mp hv)).2
      have hfs : f (Classical.choose (Finset.mem_image.mp hv)) = f r :=
        (canonicalKernel_eq_iff f _ r).mp (by rw [hp_eq, hps])
      dsimp only [Function.comp_def, toAssign]
      simp only [hv, ↓reduceDIte, hfs]
    have hrhs_eq : (U.map fun u ↦ Real.sqrt (∑ i : ι, u.2 i ^ 2)).prod =
        (∑ i : ι, ‖a i‖ ^ 2) ^ q := by
      simp only [U, List.map_map, Function.comp_def, List.map_const', List.length_finRange,
        List.prod_replicate, k, pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    let F : ({v // v ∈ V} → ι) → ℝ := fun x ↦
      (U.map fun u ↦ if h1 : u.1 ∈ V then u.2 (x ⟨u.1, h1⟩) else 0).prod
    calc ∑ f ∈ Good.filter (fun f ↦ canonicalKernel f = p), (∏ r : Fin k, ‖a (f r)‖)
        = ∑ f ∈ Good.filter (fun f ↦ canonicalKernel f = p), F (toAssign f) :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ x ∈ (Good.filter fun f ↦ canonicalKernel f = p).image toAssign, F x :=
          (Finset.sum_image (f := F) (fun f₁ hf₁ f₂ hf₂ h ↦ hinj hf₁ hf₂ h)).symm
      _ ≤ ∑ x : {v // v ∈ V} → ι, F x :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ List.prod_nonneg fun r hr ↦ by
            rcases List.mem_map.mp hr with ⟨u, hu, rfl⟩
            split_ifs
            · exact (hU u hu).2 _
            · exact le_rfl
      _ ≤ (U.map fun u ↦ Real.sqrt (∑ i : ι, u.2 i ^ 2)).prod := hgf
      _ = (∑ i : ι, ‖a i‖ ^ 2) ^ q := hrhs_eq
  have hValidP_card : (ValidP.card : ℝ) ≤ (k : ℝ) ^ k := by
    have hle : ValidP.card ≤ Fintype.card (Fin k → Fin k) := Finset.card_le_univ ValidP
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  calc ‖∑ f ∈ Good, (∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P‖
      ≤ ∑ f ∈ Good, ‖(∏ r : Fin k, c r (f r)) * ∫ ω, (∏ r : Fin k, g r (f r) ω) ∂P‖ :=
        norm_sum_le _ _
    _ ≤ ∑ f ∈ Good, ((k : ℝ) * M) * ∏ r : Fin k, ‖a (f r)‖ :=
        Finset.sum_le_sum fun f _ ↦ hterm_le f
    _ = ((k : ℝ) * M) * ∑ f ∈ Good, ∏ r : Fin k, ‖a (f r)‖ := by rw [← Finset.mul_sum]
    _ = ((k : ℝ) * M) * ∑ p ∈ ValidP,
          ∑ f ∈ Good.filter (fun f ↦ canonicalKernel f = p), ∏ r : Fin k, ‖a (f r)‖ := by
        rw [Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ((k : ℝ) * M) * ∑ _p ∈ ValidP, (∑ i : ι, ‖a i‖ ^ 2) ^ q := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfiber_le) (by positivity)
    _ = ((k : ℝ) * M) * (ValidP.card : ℝ) * (∑ i : ι, ‖a i‖ ^ 2) ^ q := by
        simp [mul_assoc]
    _ ≤ ((k : ℝ) * M) * ((k : ℝ) ^ k) * (∑ i : ι, ‖a i‖ ^ 2) ^ q := by
        have hsum_nn : 0 ≤ (∑ i : ι, ‖a i‖ ^ 2) ^ q :=
          pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hValidP_card (by positivity)) hsum_nn
    _ = (2 * q : ℝ) * M * ((2 * q : ℝ) ^ (2 * q)) * (∑ i : ι, ‖a i‖ ^ 2) ^ q := by
        simp [k]

/-- **`L^{2q}` moment bound for off-diagonal quadratic forms in independent centered variables.** -/
theorem bulk_int_norm_offDiagQuad_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 1 ≤ q) (B : Matrix ι ι ℂ) {ξ : ι → Ω → ℂ}
    (hindep : iIndepFun ξ P) (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (hLp : ∀ i, MemLp (ξ i) (4 * q) P) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ i, ∫ ω, ‖ξ i ω‖ ^ (4 * q) ∂P ≤ M) :
    ∫ ω, ‖offDiagQuadForm B ξ ω‖ ^ (2 * q) ∂P ≤
      (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q)) *
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q := by
  set k : ℕ := 2 * q
  set m : ℕ := 4 * q
  have hm : 1 ≤ m := by omega
  have hLp' : ∀ i, MemLp (ξ i) (m : ℝ≥0∞) P := fun i ↦ by simpa [m] using hLp i
  let OffIdx := {p : ι × ι // p.1 ≠ p.2}
  let eFin : Fin k × Fin 2 ≃ Fin m :=
    finProdFinEquiv.trans (finCongr (show k * 2 = m by omega))
  let W (i j : ι) : ℝ := if i = j then 0 else ‖B i j‖
  have hW_nn (i j : ι) : 0 ≤ W i j := by
    dsimp only [W]; split_ifs <;> [exact le_rfl; exact norm_nonneg _]
  have hW_sq : ∑ i : ι, ∑ j : ι, W i j ^ 2 = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : W i i ^ 2 = 0 := by simp [W]
    rw [hdiag, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [W, (Finset.ne_of_mem_erase hj).symm]
  let coeff (r : Fin k) (p : OffIdx) : ℂ :=
    if r.val < q then B p.val.1 p.val.2 else conj (B p.val.1 p.val.2)
  let factor (f : Fin k → OffIdx) (s : Fin m) (ω : Ω) : ℂ :=
    let rb := eFin.symm s
    if rb.1.val < q then
      if rb.2 = 0 then star (ξ (f rb.1).val.1 ω) else ξ (f rb.1).val.2 ω
    else
      if rb.2 = 0 then ξ (f rb.1).val.1 ω else star (ξ (f rb.1).val.2 ω)
  let flatIdx (f : Fin k → OffIdx) (s : Fin m) : ι :=
    let rb := eFin.symm s
    if rb.2 = 0 then (f rb.1).val.1 else (f rb.1).val.2
  let conjFlag (s : Fin m) : Bool :=
    let rb := eFin.symm s
    if rb.1.val < q then decide (rb.2 = 0) else decide (rb.2 ≠ 0)
  have hfactor_eq (f : Fin k → OffIdx) (s : Fin m) (ω : Ω) :
      factor f s ω =
        if conjFlag s then star (ξ (flatIdx f s) ω) else ξ (flatIdx f s) ω := by
    dsimp only [factor, flatIdx, conjFlag]
    by_cases hq' : (eFin.symm s).1.val < q <;> by_cases h0 : (eFin.symm s).2 = 0 <;> simp [hq', h0]
  have hoff_sum (ω : Ω) :
      offDiagQuadForm B ξ ω =
          ∑ p : OffIdx, B p.val.1 p.val.2 * (star (ξ p.val.1 ω) * ξ p.val.2 ω) := by
    rw [offDiagQuadForm_def]
    let S : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have h1 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (ξ i ω) * B i j * ξ j ω) =
        ∑ p ∈ S, B p.1 p.2 * (star (ξ p.1 ω) * ξ p.2 ω) := by
      rw [show S = (Finset.univ ×ˢ Finset.univ).filter fun p : ι × ι ↦ p.1 ≠ p.2 by
        ext ⟨i, j⟩; simp [S], Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (fun j ↦ i ≠ j) = Finset.univ.erase i by
        ext j; simp [ne_comm]]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    exact Finset.sum_subtype S (p := fun p : ι × ι ↦ p.1 ≠ p.2) (fun p ↦ by simp [S])
      (fun p ↦ B p.1 p.2 * (star (ξ p.1 ω) * ξ p.2 ω))
  have hexpand (ω : Ω) :
      ((‖offDiagQuadForm B ξ ω‖ ^ k : ℝ) : ℂ) =
        ∑ f : Fin k → OffIdx, (∏ r : Fin k, coeff r (f r)) * (∏ s : Fin m, factor f s ω) := by
    rw [norm_pow_two_mul_eq_prod]
    have hstep (r : Fin k) :
        (if r.val < q then offDiagQuadForm B ξ ω else conj (offDiagQuadForm B ξ ω)) =
          ∑ p : OffIdx, coeff r p *
            ((if r.val < q then star (ξ p.val.1 ω) else ξ p.val.1 ω) *
              (if r.val < q then ξ p.val.2 ω else star (ξ p.val.2 ω))) := by
      rw [hoff_sum ω]; split_ifs with hr
      · simp [coeff, hr]
      · simp only [coeff, hr, ↓reduceIte, map_sum, map_mul, Complex.star_def, conj_conj]
    simp_rw [hstep, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp eFin, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fin.prod_univ_two]
    simp only [factor, Equiv.symm_apply_apply]
    by_cases hr : r.val < q <;> simp [hr]
  have hint (f : Fin k → OffIdx) :
      Integrable (fun ω ↦ (∏ r : Fin k, coeff r (f r)) * (∏ s : Fin m, factor f s ω)) P := by
    refine (integrable_prod_fin hm (g := fun s ω ↦ factor f s ω) fun s ↦ ?_).const_mul _
    simp_rw [hfactor_eq f s]
    split_ifs
    · exact (hLp' (flatIdx f s)).star
    · exact hLp' (flatIdx f s)
  have hcomplex : ((∫ ω, ‖offDiagQuadForm B ξ ω‖ ^ k ∂P : ℝ) : ℂ) =
      ∑ f : Fin k → OffIdx,
        (∏ r : Fin k, coeff r (f r)) * ∫ ω, (∏ s : Fin m, factor f s ω) ∂P := by
    rw [← integral_complex_ofReal]
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ fun f _ ↦ hint f]
    exact Finset.sum_congr rfl fun f _ ↦ integral_const_mul _ _
  have hreal_eq : ∫ ω, ‖offDiagQuadForm B ξ ω‖ ^ k ∂P =
      ‖∑ f : Fin k → OffIdx,
        (∏ r : Fin k, coeff r (f r)) * ∫ ω, (∏ s : Fin m, factor f s ω) ∂P‖ := by
    have := congrArg norm hcomplex
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at this
    exact this
  rw [hreal_eq]
  let Good : Finset (Fin k → OffIdx) :=
    Finset.univ.filter fun f ↦ ∀ s : Fin m, ∃ t, t ≠ s ∧ flatIdx f t = flatIdx f s
  have hvanish : ∀ f : Fin k → OffIdx, f ∉ Good →
      (∏ r : Fin k, coeff r (f r)) * ∫ ω, (∏ s : Fin m, factor f s ω) ∂P = 0 := by
    intro f hf
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists,
      not_and] at hf
    obtain ⟨s₀, hs₀⟩ := hf
    have h0 := integral_prod_fin_eq_zero_of_singleton hindep hmean hLp' (flatIdx f) conjFlag s₀ hs₀
    simp_rw [hfactor_eq f]
    rw [h0, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ Good) fun f _ hf ↦ hvanish f hf]
  have hterm_le (f : Fin k → OffIdx) :
      ‖(∏ r : Fin k, coeff r (f r)) * ∫ ω, (∏ s : Fin m, factor f s ω) ∂P‖ ≤
        ((m : ℝ) * M) * ∏ r : Fin k, W (f r).val.1 (f r).val.2 := by
    rw [norm_mul, norm_prod, mul_comm]
    have hc_norm : ∏ r : Fin k, ‖coeff r (f r)‖ = ∏ r : Fin k, W (f r).val.1 (f r).val.2 :=
      Finset.prod_congr rfl fun r _ ↦ by
        dsimp only [coeff, W]; simp only [(f r).property, ↓reduceIte]; split_ifs <;> simp
    rw [hc_norm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun r _ ↦ hW_nn _ _)
    refine norm_integral_prod_fin_le hm (g := fun s ω ↦ factor f s ω) (fun s ↦ ?_) (fun s ↦ ?_)
    · simp_rw [hfactor_eq f s]; split_ifs
      · exact (hLp' (flatIdx f s)).star
      · exact hLp' (flatIdx f s)
    · have hnorm_g : (fun ω ↦ ‖factor f s ω‖ ^ m) = fun ω ↦ ‖ξ (flatIdx f s) ω‖ ^ m := by
        funext ω; rw [hfactor_eq f s]; split_ifs <;> simp
      rw [hnorm_g]; exact hM (flatIdx f s)
  let ValidP : Finset (Fin m → Fin m) :=
    Finset.univ.filter fun p ↦
      (∀ s : Fin m, 2 ≤ (Finset.univ.filter fun t ↦ p t = p s).card) ∧
      (∀ r : Fin k, p (eFin (r, 0)) ≠ p (eFin (r, 1)))
  have hmaps : ∀ f ∈ Good, canonicalKernel (flatIdx f) ∈ ValidP := by
    intro f hf
    have hfg := (Finset.mem_filter.mp hf).2
    simp only [ValidP, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun s ↦ ?_, fun r hEq ↦ ?_⟩
    · obtain ⟨t, hts, hft⟩ := hfg s
      exact Finset.one_lt_card.mpr ⟨s, by simp, t,
        by simp [(canonicalKernel_eq_iff (flatIdx f) t s).mpr hft], hts.symm⟩
    · have hflat := (canonicalKernel_eq_iff (flatIdx f) _ _).mp hEq
      simp only [flatIdx, Equiv.symm_apply_apply, ↓reduceIte, one_ne_zero] at hflat
      exact (f r).property hflat
  have hfiber_le (p : Fin m → Fin m) (hp : p ∈ ValidP) :
      ∑ f ∈ Good.filter (fun f ↦ canonicalKernel (flatIdx f) = p),
        (∏ r : Fin k, W (f r).val.1 (f r).val.2) ≤
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q := by
    have ⟨hp_deg, hp_loopless⟩ := (Finset.mem_filter.mp hp).2
    set V : Finset ℕ := Finset.univ.image fun s : Fin m ↦ (p s).val
    let E : List (ℕ × ℕ × (ι → ι → ℝ)) :=
      (List.finRange k).map fun r ↦ ((p (eFin (r, 0))).val, (p (eFin (r, 1))).val, W)
    have hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.1 ≠ e.2.1 ∧ ∀ a b, 0 ≤ e.2.2 a b := by
      intro e he
      rcases List.mem_map.mp he with ⟨r, _, rfl⟩
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun h ↦ hp_loopless r (Fin.ext h), hW_nn⟩
    have hdeg : ∀ v ∈ V,
        E.countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) +
          ([] : List (ℕ × (ι → ℝ))).countP (fun u ↦ decide (u.1 = v)) ≥ 2 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨s₀, _, rfl⟩
      simp only [List.countP_nil, add_zero, E, List.countP_map]
      have hcnt_sum :
          (List.finRange k).countP
              (fun r : Fin k ↦ decide ((p (eFin (r, 0))).val = (p s₀).val ∨
                (p (eFin (r, 1))).val = (p s₀).val)) =
            (Finset.univ.filter fun s : Fin m ↦ p s = p s₀).card := by
        rw [List.countP_eq_length_filter]
        have hnd := (List.nodup_finRange k).filter
          (fun r : Fin k ↦ decide ((p (eFin (r, 0))).val = (p s₀).val ∨
            (p (eFin (r, 1))).val = (p s₀).val))
        rw [← List.toFinset_card_of_nodup hnd]
        have hcard_lhs :
            ((List.finRange k).filter (fun r : Fin k ↦ decide ((p (eFin (r, 0))).val = (p s₀).val ∨
                (p (eFin (r, 1))).val = (p s₀).val))).toFinset.card =
            ∑ r : Fin k,
              ((if p (eFin (r, 0)) = p s₀ then 1 else 0) +
                (if p (eFin (r, 1)) = p s₀ then 1 else 0)) := by
          have hset :
              ((List.finRange k).filter (fun r : Fin k ↦
                  decide ((p (eFin (r, 0))).val = (p s₀).val ∨
                    (p (eFin (r, 1))).val = (p s₀).val))).toFinset =
                Finset.univ.filter fun r : Fin k ↦
                  p (eFin (r, 0)) = p s₀ ∨ p (eFin (r, 1)) = p s₀ := by
            ext r; simp [Fin.ext_iff]
          rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hne := hp_loopless r
          by_cases h0 : p (eFin (r, 0)) = p s₀ <;> by_cases h1 : p (eFin (r, 1)) = p s₀
          · exact absurd (h0.trans h1.symm) hne
          · simp [h0, h1]
          · simp [h0, h1]
          · simp [h0, h1]
        rw [hcard_lhs, Finset.card_filter, ← Equiv.sum_comp eFin, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [Fin.sum_univ_two]
      have hcomp :
          List.countP
              ((fun e : ℕ × ℕ × (ι → ι → ℝ) ↦ decide (e.1 = (p s₀).val ∨ e.2.1 = (p s₀).val)) ∘
                fun r : Fin k ↦ ((p (eFin (r, 0))).val, (p (eFin (r, 1))).val, W))
              (List.finRange k) =
            (List.finRange k).countP
              (fun r : Fin k ↦ decide ((p (eFin (r, 0))).val = (p s₀).val ∨
                (p (eFin (r, 1))).val = (p s₀).val)) := rfl
      rw [hcomp, hcnt_sum]
      exact hp_deg s₀
    have hgf := graphFrobenius_le V E [] hE (by simp) hdeg
    simp only [List.map_nil, List.prod_nil, mul_one] at hgf
    let toAssign (f : Fin k → OffIdx) (v : {v // v ∈ V}) : ι :=
      flatIdx f (Classical.choose (Finset.mem_image.mp v.property))
    have hassign_eq (f : Fin k → OffIdx) (hf : canonicalKernel (flatIdx f) = p) (s : Fin m) :
        toAssign f ⟨(p s).val, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩ = flatIdx f s := by
      have hv : (p s).val ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ s)
      set t := Classical.choose (Finset.mem_image.mp hv)
      have hpt : p t = p s := Fin.ext (Classical.choose_spec (Finset.mem_image.mp hv)).2
      exact (canonicalKernel_eq_iff (flatIdx f) t s).mp (by rw [hf, hpt])
    have hinj : Set.InjOn toAssign (Good.filter fun f ↦ canonicalKernel (flatIdx f) = p) := by
      intro f₁ hf₁ f₂ hf₂ heq
      have hp1 : canonicalKernel (flatIdx f₁) = p := (Finset.mem_filter.mp hf₁).2
      have hp2 : canonicalKernel (flatIdx f₂) = p := (Finset.mem_filter.mp hf₂).2
      funext r; apply Subtype.ext; apply Prod.ext
      · have h := congrFun heq
          ⟨(p (eFin (r, 0))).val, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        rw [hassign_eq f₁ hp1, hassign_eq f₂ hp2] at h
        simpa [flatIdx] using h
      · have h := congrFun heq
          ⟨(p (eFin (r, 1))).val, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        rw [hassign_eq f₁ hp1, hassign_eq f₂ hp2] at h
        simpa [flatIdx] using h
    let F : ({v // v ∈ V} → ι) → ℝ := fun x ↦
      (E.map fun e ↦ if h1 : e.1 ∈ V then if h2 : e.2.1 ∈ V then
        e.2.2 (x ⟨e.1, h1⟩) (x ⟨e.2.1, h2⟩) else 0 else 0).prod
    have hterm_eq : ∀ f ∈ Good.filter (fun f ↦ canonicalKernel (flatIdx f) = p),
        (∏ r : Fin k, W (f r).val.1 (f r).val.2) = F (toAssign f) := by
      intro f hf
      have hp_eq : canonicalKernel (flatIdx f) = p := (Finset.mem_filter.mp hf).2
      dsimp only [F]
      simp only [E, List.map_map]
      rw [← Fin.prod_univ_def]
      congr 1; funext r
      have hv0 : (p (eFin (r, 0))).val ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hv1 : (p (eFin (r, 1))).val ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      dsimp only [Function.comp_def]
      simp only [hv0, hv1, ↓reduceDIte]
      rw [hassign_eq f hp_eq, hassign_eq f hp_eq]
      simp [flatIdx]
    have hrhs_eq : (E.map fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)).prod =
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q := by
      simp only [E, List.map_map, Function.comp_def, List.map_const', List.length_finRange,
        List.prod_replicate, hW_sq, k, pow_mul,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ f ∈ Good.filter (fun f ↦ canonicalKernel (flatIdx f) = p),
            (∏ r : Fin k, W (f r).val.1 (f r).val.2)
        = ∑ f ∈ Good.filter (fun f ↦ canonicalKernel (flatIdx f) = p), F (toAssign f) :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ x ∈ (Good.filter fun f ↦ canonicalKernel (flatIdx f) = p).image toAssign, F x :=
          (Finset.sum_image (f := F) (fun f₁ hf₁ f₂ hf₂ h ↦ hinj hf₁ hf₂ h)).symm
      _ ≤ ∑ x : {v // v ∈ V} → ι, F x :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ List.prod_nonneg fun r hr ↦ by
            rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
            split_ifs
            · exact (hE e he).2.2.2 _ _
            · exact le_rfl
            · exact le_rfl
      _ ≤ (E.map fun e ↦ Real.sqrt (∑ a : ι, ∑ b : ι, e.2.2 a b ^ 2)).prod := hgf
      _ = (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q := hrhs_eq
  have hValidP_card : (ValidP.card : ℝ) ≤ (m : ℝ) ^ m := by
    have hle : ValidP.card ≤ Fintype.card (Fin m → Fin m) := Finset.card_le_univ ValidP
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  calc ‖∑ f ∈ Good, (∏ r : Fin k, coeff r (f r)) * ∫ ω, (∏ s : Fin m, factor f s ω) ∂P‖
      ≤ ∑ f ∈ Good, ‖(∏ r : Fin k, coeff r (f r)) * ∫ ω, (∏ s : Fin m, factor f s ω) ∂P‖ :=
        norm_sum_le _ _
    _ ≤ ∑ f ∈ Good, ((m : ℝ) * M) * ∏ r : Fin k, W (f r).val.1 (f r).val.2 :=
        Finset.sum_le_sum fun f _ ↦ hterm_le f
    _ = ((m : ℝ) * M) * ∑ f ∈ Good, ∏ r : Fin k, W (f r).val.1 (f r).val.2 := by
        rw [← Finset.mul_sum]
    _ = ((m : ℝ) * M) * ∑ p ∈ ValidP,
          ∑ f ∈ Good.filter (fun f ↦ canonicalKernel (flatIdx f) = p),
            ∏ r : Fin k, W (f r).val.1 (f r).val.2 := by
        rw [Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ((m : ℝ) * M) * ∑ _p ∈ ValidP,
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfiber_le) (by positivity)
    _ = ((m : ℝ) * M) * (ValidP.card : ℝ) *
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q := by
        simp [mul_assoc]
    _ ≤ ((m : ℝ) * M) * ((m : ℝ) ^ m) *
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q := by
        have hsum_nn : 0 ≤ (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q :=
          pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hValidP_card (by positivity)) hsum_nn
    _ = (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q)) *
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ q := by
        simp [m]

/-- **`L^{2q}` moment bound for bilinear forms in two jointly independent centered vectors.** -/
theorem integral_norm_bilinearForm_pow_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {q : ℕ} (hq : 1 ≤ q)
    (B : ι₁ → ι₂ → ℂ) {ξ : ι₁ → Ω → ℂ} {η : ι₂ → Ω → ℂ}
    (hindep : iIndepFun (Sum.elim ξ η) P)
    (hmean₁ : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hmean₂ : ∀ j, ∫ ω, η j ω ∂P = 0)
    (hLp₁ : ∀ i, MemLp (ξ i) (4 * q) P) (hLp₂ : ∀ j, MemLp (η j) (4 * q) P)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM₁ : ∀ i, ∫ ω, ‖ξ i ω‖ ^ (4 * q) ∂P ≤ M) (hM₂ : ∀ j, ∫ ω, ‖η j ω‖ ^ (4 * q) ∂P ≤ M) :
    ∫ ω, ‖∑ i : ι₁, ∑ j : ι₂, star (ξ i ω) * B i j * η j ω‖ ^ (2 * q) ∂P ≤
      (4 * q : ℝ) * M * ((4 * q : ℝ) ^ (4 * q)) *
        (∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2) ^ q := by
  classical
  let B' : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := fun x y ↦
    match x, y with
    | Sum.inl i, Sum.inr j => B i j
    | _, _ => 0
  have hoff_eq (ω : Ω) :
      offDiagQuadForm B' (Sum.elim ξ η) ω =
        ∑ i : ι₁, ∑ j : ι₂, star (ξ i ω) * B i j * η j ω := by
    rw [offDiagQuadForm_def, Fintype.sum_sum_type]
    have hright : ∑ j : ι₂, ∑ y ∈ Finset.univ.erase (Sum.inr j),
        star (Sum.elim ξ η (Sum.inr j) ω) * B' (Sum.inr j) y * Sum.elim ξ η y ω = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ by
        cases y <;> simp [B']
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (Sum.inl i))]
    have hdiag : star (Sum.elim ξ η (Sum.inl i) ω) * B' (Sum.inl i) (Sum.inl i) *
        Sum.elim ξ η (Sum.inl i) ω = 0 := by simp [B']
    rw [hdiag, sub_zero, Fintype.sum_sum_type]
    have hleft : ∑ i' : ι₁,
        star (Sum.elim ξ η (Sum.inl i) ω) * B' (Sum.inl i) (Sum.inl i') *
          Sum.elim ξ η (Sum.inl i') ω = 0 :=
      Finset.sum_eq_zero fun i' _ ↦ by simp [B']
    rw [hleft, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [B']
  have hnorm_eq :
      ∑ x : ι₁ ⊕ ι₂, ∑ y ∈ Finset.univ.erase x, ‖B' x y‖ ^ 2 =
        ∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2 := by
    rw [Fintype.sum_sum_type]
    have hright : ∑ j : ι₂, ∑ y ∈ Finset.univ.erase (Sum.inr j), ‖B' (Sum.inr j) y‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ by cases y <;> simp [B']
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (Sum.inl i))]
    have hdiag : ‖B' (Sum.inl i) (Sum.inl i)‖ ^ 2 = 0 := by simp [B']
    rw [hdiag, sub_zero, Fintype.sum_sum_type]
    have hleft : ∑ i' : ι₁, ‖B' (Sum.inl i) (Sum.inl i')‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i' _ ↦ by simp [B']
    rw [hleft, zero_add]
  have hbound := bulk_int_norm_offDiagQuad_pow_le hq B' hindep
    (fun x ↦ by cases x with | inl i => exact hmean₁ i | inr j => exact hmean₂ j)
    (fun x ↦ by cases x with | inl i => exact hLp₁ i | inr j => exact hLp₂ j)
    hM_nn
    (fun x ↦ by cases x with | inl i => exact hM₁ i | inr j => exact hM₂ j)
  simpa only [hoff_eq, hnorm_eq] using hbound

end HighMoments

/-! ### Flat variance matrix contraction and vector self-consistent stability -/

section FlatVariance

/-- On zero-mean vectors `∑ j, v j = 0`, a flat nonnegative variance matrix `S` contracts `ℓ^∞`
by `1 - c₁ + (c₃ + 2 c₁) / N`. -/
theorem norm_flatVariance_mulVec_le {N : ℕ} (hN : 1 ≤ N)
    {c₁ c₃ : ℝ} (hc₁ : 0 < c₁)
    (S : Matrix (Fin N) (Fin N) ℝ)
    (hnn : ∀ i j, 0 ≤ S i j)
    (hlo : ∀ i j, i ≠ j → c₁ / N ≤ S i j)
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    {v : Fin N → ℂ} (hmean : ∑ j : Fin N, v j = 0)
    {B : ℝ} (hvB : ∀ j, ‖v j‖ ≤ B) (i : Fin N) :
    ‖∑ j : Fin N, (S i j : ℂ) * v j‖ ≤ (1 - c₁ + (c₃ + 2 * c₁) / N) * B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hshift : ∑ j : Fin N, (S i j : ℂ) * v j =
      ∑ j : Fin N, ((S i j - c₁ / N : ℝ) : ℂ) * v j := by
    have hsub : ∑ j : Fin N, ((c₁ / N : ℝ) : ℂ) * v j = 0 := by
      rw [← Finset.mul_sum, hmean, mul_zero]
    have hrew : ∑ j : Fin N, ((S i j - c₁ / N : ℝ) : ℂ) * v j =
        (∑ j : Fin N, (S i j : ℂ) * v j) - ∑ j : Fin N, ((c₁ / N : ℝ) : ℂ) * v j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [hrew, hsub, sub_zero]
  rw [hshift]
  have hBnn : 0 ≤ B := (norm_nonneg (v i)).trans (hvB i)
  have hrow_hi : ∑ j : Fin N, S i j ≤ 1 + c₃ / N := by linarith [(abs_le.mp (hrow i)).2]
  have hdiag_le : -S i i + |S i i - c₁ / N| ≤ c₁ / N := by
    rcases le_total (c₁ / N) (S i i) with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith [div_pos hc₁ hNpos]
    · rw [abs_of_nonpos (by linarith)]; linarith [hnn i i]
  have hsum_abs : ∑ j : Fin N, |S i j - c₁ / N| ≤ 1 - c₁ + (c₃ + 2 * c₁) / N := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, |S i j - c₁ / N| =
        ∑ j ∈ Finset.univ.erase i, (S i j - c₁ / N) :=
      Finset.sum_congr rfl fun j hj ↦
        abs_of_nonneg (sub_nonneg.mpr (hlo i j (Finset.ne_of_mem_erase hj).symm))
    rw [hoff, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, S i j = (∑ j : Fin N, S i j) - S i i := by
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ S i j) (Finset.mem_univ i)]
    rw [hsum_erase, Nat.cast_sub hN, Nat.cast_one]
    have hmul : ((N : ℝ) - 1) * (c₁ / N) = c₁ - c₁ / N := by field_simp [hNpos.ne']
    rw [hmul, add_div, mul_div_assoc]
    linarith [hrow_hi, hdiag_le]
  calc ‖∑ j : Fin N, ((S i j - c₁ / N : ℝ) : ℂ) * v j‖
      ≤ ∑ j : Fin N, ‖((S i j - c₁ / N : ℝ) : ℂ) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin N, |S i j - c₁ / N| * B := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hvB j) (abs_nonneg _)
    _ = (∑ j : Fin N, |S i j - c₁ / N|) * B := by rw [← Finset.sum_mul]
    _ ≤ (1 - c₁ + (c₃ + 2 * c₁) / N) * B := mul_le_mul_of_nonneg_right hsum_abs hBnn

/-- **Vector self-consistent semicircle stability.** Given a flat symmetric variance matrix `S` and
`u, Z : Fin N → ℂ` satisfying the cleared-denominator self-consistent equation
`u_i - m² (S u)_i = m u_i (S u)_i - m (m + u_i) Z'_i` at `z ∈ ℂ₊` (`m = m_sc(z)`), decompose
`u_i = ū + v_i` with `ū = N⁻¹ ∑ u_j`. Then:
1. If `‖u‖_∞ ≤ c₁ / 24` and `2 (c₃ + 2 c₁) ≤ c₁ N`, then
   `‖v_i‖ ≤ (16 / c₁) (‖Z'‖_∞ + (c₃ / N) ‖u‖_∞)` for every `i`;
2. `semicircleResidual 0 1 z (m + ū)` equals the exact quadratic-plus-error average identity. -/
theorem vectorSemicircle_stability {N : ℕ} (hN : 1 ≤ N)
    {c₁ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃) (hN_large : 2 * (c₃ + 2 * c₁) ≤ c₁ * N)
    (S : Matrix (Fin N) (Fin N) ℝ)
    (hsym : ∀ i j, S i j = S j i) (hnn : ∀ i j, 0 ≤ S i j)
    (hlo : ∀ i j, i ≠ j → c₁ / N ≤ S i j)
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    {z : ℂ} (hz : 0 < z.im) (u Z' : Fin N → ℂ)
    (heq : ∀ i,
      let m := resolventTransform (semicircleReal 0 1) z
      u i - m ^ 2 * (∑ j : Fin N, (S i j : ℂ) * u j) =
        m * u i * (∑ j : Fin N, (S i j : ℂ) * u j) - m * (m + u i) * Z' i)
    {U B_Z : ℝ} (hU_le : U ≤ c₁ / 24) (hU : ∀ i, ‖u i‖ ≤ U) (hZ : ∀ i, ‖Z' i‖ ≤ B_Z) :
    let m := resolventTransform (semicircleReal 0 1) z
    let ubar : ℂ := ((N : ℂ)⁻¹) * ∑ i : Fin N, u i
    let v : Fin N → ℂ := fun i ↦ u i - ubar
    let r : Fin N → ℝ := fun i ↦ ∑ j : Fin N, S i j
    (∀ i, ‖v i‖ ≤ (16 / c₁) * (B_Z + (c₃ / N) * U)) ∧
    semicircleResidual 0 1 z (m + ubar) =
      -((N : ℂ)⁻¹ * ∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)) -
        ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i) -
        ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i) +
        ((N : ℂ)⁻¹ * ∑ i : Fin N, (m + u i) * Z' i) -
        m * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i) := by
  intro m ubar v r
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_lt : ‖m‖ < 1 := norm_resolventTransform_semicircleReal_zero_one_lt_one hz
  have hm_le : ‖m‖ ≤ 1 := hm_lt.le
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_quad : m * m + z * m + 1 = 0 := by
    simpa [m, semicircleResidual_def] using
      semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  have hU_nn : 0 ≤ U := (norm_nonneg (u ⟨0, hN⟩)).trans (hU _)
  have hBZ_nn : 0 ≤ B_Z := (norm_nonneg (Z' ⟨0, hN⟩)).trans (hZ _)
  have hfrac_le : (c₃ + 2 * c₁) / N ≤ c₁ / 2 := by
    rw [div_le_div_iff₀ hNpos zero_lt_two]; linarith
  have hcontr : 1 - c₁ + (c₃ + 2 * c₁) / N ≤ 1 - c₁ / 2 := by linarith
  have hc₁_le_two : c₁ ≤ 2 := by
    have h0 := hrow ⟨0, hN⟩
    have hsum_le : ∑ j : Fin N, S ⟨0, hN⟩ j ≤ 1 + c₃ / N := by linarith [(abs_le.mp h0).2]
    let z0 : Fin N := ⟨0, hN⟩
    have hcard_ge : ((N - 1 : ℕ) : ℝ) * (c₁ / N) ≤ ∑ j ∈ Finset.univ.erase z0, S z0 j := by
      calc ((N - 1 : ℕ) : ℝ) * (c₁ / N)
          = ∑ _j ∈ Finset.univ.erase z0, (c₁ / N) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase z0, S z0 j :=
            Finset.sum_le_sum fun j hj ↦ hlo _ _ (Finset.ne_of_mem_erase hj).symm
    have hle_sum : ∑ j ∈ Finset.univ.erase z0, S z0 j ≤ ∑ j : Fin N, S z0 j :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ hnn _ j
    have hsub_eq : ((N - 1 : ℕ) : ℝ) * (c₁ / N) = c₁ - c₁ / N := by
      rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hNpos.ne']
    have hfrac_split : c₃ / N + 2 * (c₁ / N) ≤ c₁ / 2 := by
      have : (c₃ + 2 * c₁) / N = c₃ / N + 2 * (c₁ / N) := by rw [add_div, mul_div_assoc]
      linarith
    have hc₁_div_nn : 0 ≤ c₁ / N := by positivity
    linarith
  have hU_le_1 : U ≤ 1 := by linarith
  have hv_mean : ∑ j : Fin N, v j = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ubar]
    rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul, sub_self]
  have hubar_le : ‖ubar‖ ≤ U := by
    dsimp only [ubar]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, u i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, U :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hU i) (by positivity)
      _ = U := by simp [← mul_assoc, inv_mul_cancel₀ hNpos.ne']
  -- Symmetrized average identity: ∑_i (S x)_i = ∑_j r_j x_j
  have hS_sum (x : Fin N → ℂ) :
      ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * x j = ∑ j : Fin N, (r j : ℂ) * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.sum_mul, hsym _ j, r, Complex.ofReal_sum]
  have hS_avg_v : (N : ℂ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * v j =
      (N : ℂ)⁻¹ * ∑ j : Fin N, ((r j - 1 : ℝ) : ℂ) * v j := by
    rw [hS_sum v]; congr 1
    have h0 : ∑ j : Fin N, (1 : ℂ) * v j = 0 := by simpa using hv_mean
    rw [← sub_zero (∑ j : Fin N, (r j : ℂ) * v j), ← h0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hS_avg_u : (N : ℂ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * u j =
      ubar + (N : ℂ)⁻¹ * ∑ j : Fin N, ((r j - 1 : ℝ) : ℂ) * u j := by
    rw [hS_sum u]
    have hsplit : ∑ j : Fin N, (r j : ℂ) * u j =
        (∑ j : Fin N, u j) + ∑ j : Fin N, ((r j - 1 : ℝ) : ℂ) * u j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [hsplit, mul_add]
  -- Decomposition of (S u)_i = ubar + ubar * (r_i - 1) + (S v)_i
  have hSu_decomp (i : Fin N) :
      ∑ j : Fin N, (S i j : ℂ) * u j =
        ubar + ubar * ((r i - 1 : ℝ) : ℂ) + ∑ j : Fin N, (S i j : ℂ) * v j := by
    have hu_eq (j : Fin N) : u j = ubar + v j := by simp [v]
    simp_rw [hu_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
    change (r i : ℂ) * ubar + _ = _; push_cast; ring
  -- Average of u_i * (S u)_i - ubar^2
  have hquad_avg :
      (N : ℂ)⁻¹ * ∑ i : Fin N, u i * (∑ j : Fin N, (S i j : ℂ) * u j) - ubar ^ 2 =
        ((N : ℂ)⁻¹ * ∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)) +
          ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i) +
          ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i) := by
    have hterm (i : Fin N) :
        u i * (∑ j : Fin N, (S i j : ℂ) * u j) =
          ubar ^ 2 + ubar * v i + ubar * (∑ j : Fin N, (S i j : ℂ) * v j) +
            v i * (∑ j : Fin N, (S i j : ℂ) * v j) +
            ubar * (((r i - 1 : ℝ) : ℂ) * u i) := by
      rw [hSu_decomp i]
      have hu : u i = ubar + v i := by simp [v]
      conv_lhs => rw [hu]
      linear_combination -ubar * ((r i - 1 : ℝ) : ℂ) * hu
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hv_mean, mul_zero, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [mul_add, add_zero]
    rw [← mul_assoc (N : ℂ)⁻¹ (N : ℂ), inv_mul_cancel₀ hNne, one_mul,
      mul_left_comm (N : ℂ)⁻¹ ubar, hS_avg_v, mul_left_comm (N : ℂ)⁻¹ ubar]
    ring
  -- Average the main equation heq to obtain the semicircleResidual identity
  have havg_eq :
      ubar - m ^ 2 * (ubar + (N : ℂ)⁻¹ * ∑ j : Fin N, ((r j - 1 : ℝ) : ℂ) * u j) =
        m * ((N : ℂ)⁻¹ * ∑ i : Fin N, u i * (∑ j : Fin N, (S i j : ℂ) * u j)) -
          m * ((N : ℂ)⁻¹ * ∑ i : Fin N, (m + u i) * Z' i) := by
    have hsum_eq := congrArg (fun x ↦ (N : ℂ)⁻¹ * x)
      (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ heq i)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub] at hsum_eq
    rw [mul_left_comm (N : ℂ)⁻¹ (m ^ 2), hS_avg_u] at hsum_eq
    have h1 : (N : ℂ)⁻¹ * ∑ i : Fin N, m * u i * ∑ j : Fin N, (S i j : ℂ) * u j =
        m * ((N : ℂ)⁻¹ * ∑ i : Fin N, u i * ∑ j : Fin N, (S i j : ℂ) * u j) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    have h2 : (N : ℂ)⁻¹ * ∑ i : Fin N, m * (m + u i) * Z' i =
        m * ((N : ℂ)⁻¹ * ∑ i : Fin N, (m + u i) * Z' i) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    rw [h1, h2] at hsum_eq
    exact hsum_eq
  have hres_eq :
      semicircleResidual 0 1 z (m + ubar) =
        -((N : ℂ)⁻¹ * ∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)) -
          ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i) -
          ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i) +
          ((N : ℂ)⁻¹ * ∑ i : Fin N, (m + u i) * Z' i) -
          m * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i) := by
    apply mul_left_cancel₀ hm_ne
    rw [semicircleResidual_def]
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero]
    linear_combination (m + ubar) * hm_quad - havg_eq - m * hquad_avg
  refine ⟨?_, hres_eq⟩
  -- Now prove the sup-norm bound on v using norm_flatVariance_mulVec_le
  set Vmax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ ‖v i‖)
  have hv_le_Vmax (i : Fin N) : ‖v i‖ ≤ Vmax :=
    Finset.le_sup' (fun j : Fin N ↦ ‖v j‖) (Finset.mem_univ i)
  have hVmax_nn : 0 ≤ Vmax := (norm_nonneg _).trans (hv_le_Vmax ⟨0, hN⟩)
  have hSv_le (i : Fin N) : ‖∑ j : Fin N, (S i j : ℂ) * v j‖ ≤ (1 - c₁ / 2) * Vmax :=
    (norm_flatVariance_mulVec_le hN hc₁ S hnn hlo hrow hv_mean hv_le_Vmax i).trans
      (mul_le_mul_of_nonneg_right hcontr hVmax_nn)
  have hSv_le_Vmax (i : Fin N) : ‖∑ j : Fin N, (S i j : ℂ) * v j‖ ≤ Vmax :=
    (hSv_le i).trans (by nlinarith)
  have hr_sub (i : Fin N) : ‖((r i - 1 : ℝ) : ℂ)‖ ≤ c₃ / N := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hrow i
  have havg_r_le (x : Fin N → ℂ) {X : ℝ} (hX : ∀ i, ‖x i‖ ≤ X) :
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * x i‖ ≤ (c₃ / N) * X := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * x i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖((r i - 1 : ℝ) : ℂ) * x i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (c₃ / N) * X := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [norm_mul]
          exact mul_le_mul (hr_sub i) (hX i) (norm_nonneg _) (by positivity)
      _ = (c₃ / N) * X := by simp [← mul_assoc, inv_mul_cancel₀ hNpos.ne']
  have havg_vSv :
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖ ≤ 2 * U * Vmax := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (2 * U) * Vmax := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [norm_mul]
          have hvi : ‖v i‖ ≤ 2 * U := by
            have := norm_sub_le (u i) ubar; linarith [hU i, hubar_le]
          exact mul_le_mul hvi (hSv_le_Vmax i) (norm_nonneg _) (by positivity)
      _ = 2 * U * Vmax := by simp [← mul_assoc, inv_mul_cancel₀ hNpos.ne']
  have havg_Z :
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (m + u i) * Z' i‖ ≤ 2 * B_Z := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (m + u i) * Z' i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(m + u i) * Z' i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, 2 * B_Z := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [norm_mul]
          have hmu : ‖m + u i‖ ≤ 2 := by linarith [norm_add_le m (u i), hm_le, hU i, hU_le_1]
          exact mul_le_mul hmu (hZ i) (norm_nonneg _) (by positivity)
      _ = 2 * B_Z := by simp [← mul_assoc, inv_mul_cancel₀ hNpos.ne']
  have hv_bound (i : Fin N) :
      ‖v i‖ - (1 - c₁ / 2) * Vmax ≤ (6 * U) * Vmax + 4 * B_Z + 4 * ((c₃ / N) * U) := by
    let Sv := fun k : Fin N ↦ ∑ j : Fin N, (S k j : ℂ) * v j
    let ruAvg : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, ((r k - 1 : ℝ) : ℂ) * u k
    let rvAvg : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, ((r k - 1 : ℝ) : ℂ) * v k
    let vSvAvg : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, v k * Sv k
    let zAvg : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, (m + u k) * Z' k
    let mid : ℂ := ubar * v i + ubar * Sv i + v i * Sv i + ubar * (((r i - 1 : ℝ) : ℂ) * u i) -
      vSvAvg - ubar * rvAvg - ubar * ruAvg
    have hdiff : v i - m ^ 2 * Sv i =
        m ^ 2 * ubar * ((r i - 1 : ℝ) : ℂ) - m ^ 2 * ruAvg + m * mid -
          m * (m + u i) * Z' i + m * zAvg := by
      have hi := heq i
      have hSu := hSu_decomp i
      have hu : u i = ubar + v i := by simp [v]
      dsimp only [Sv, ruAvg, rvAvg, vSvAvg, zAvg, mid]
      linear_combination hi - havg_eq - m * hquad_avg + (m ^ 2 + m * u i) * hSu -
        m * ubar * ((r i - 1 : ℝ) : ℂ) * hu
    have hnorm_lhs : ‖v i‖ - (1 - c₁ / 2) * Vmax ≤ ‖v i - m ^ 2 * Sv i‖ := by
      have hm2 : ‖m ^ 2 * Sv i‖ ≤ (1 - c₁ / 2) * Vmax := by
        rw [norm_mul, norm_pow]
        have hm2_le : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
        exact (mul_le_mul hm2_le (hSv_le i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [norm_sub_norm_le (v i) (m ^ 2 * Sv i)]
    have hnorm_rhs : ‖v i - m ^ 2 * Sv i‖ ≤
        (6 * U) * Vmax + 4 * B_Z + 4 * ((c₃ / N) * U) := by
      rw [hdiff]
      have hm2_le : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
      have hU_half : U ≤ 1 / 2 := by linarith
      have ht1 : ‖m ^ 2 * ubar * ((r i - 1 : ℝ) : ℂ)‖ ≤ (c₃ / N) * U := by
        rw [norm_mul, norm_mul]
        calc ‖m ^ 2‖ * ‖ubar‖ * ‖((r i - 1 : ℝ) : ℂ)‖
            ≤ 1 * U * (c₃ / N) :=
              mul_le_mul (mul_le_mul hm2_le hubar_le (norm_nonneg _) zero_le_one)
                (hr_sub i) (norm_nonneg _) (by positivity)
          _ = (c₃ / N) * U := by ring
      have ht2 : ‖m ^ 2 * ruAvg‖ ≤ (c₃ / N) * U := by
        rw [norm_mul]
        exact (mul_le_mul hm2_le (havg_r_le u hU) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hmid_le : ‖mid‖ ≤ 6 * U * Vmax + 2 * ((c₃ / N) * U) := by
        have h1 : ‖ubar * v i‖ ≤ U * Vmax := by
          rw [norm_mul]; exact mul_le_mul hubar_le (hv_le_Vmax i) (norm_nonneg _) hU_nn
        have h2 : ‖ubar * Sv i‖ ≤ U * Vmax := by
          rw [norm_mul]; exact mul_le_mul hubar_le (hSv_le_Vmax i) (norm_nonneg _) hU_nn
        have h3 : ‖v i * Sv i‖ ≤ 2 * U * Vmax := by
          rw [norm_mul]
          have hvi : ‖v i‖ ≤ 2 * U := by linarith [norm_sub_le (u i) ubar, hU i, hubar_le]
          exact mul_le_mul hvi (hSv_le_Vmax i) (norm_nonneg _) (by positivity)
        have h4 : ‖ubar * (((r i - 1 : ℝ) : ℂ) * u i)‖ ≤ (1 / 2) * ((c₃ / N) * U) := by
          calc ‖ubar * (((r i - 1 : ℝ) : ℂ) * u i)‖
              = ‖ubar‖ * ‖((r i - 1 : ℝ) : ℂ) * u i‖ := norm_mul _ _
            _ = ‖ubar‖ * (‖((r i - 1 : ℝ) : ℂ)‖ * ‖u i‖) := by rw [norm_mul ((r i - 1 : ℝ) : ℂ)]
            _ ≤ (1 / 2) * ((c₃ / N) * U) :=
                mul_le_mul (hubar_le.trans hU_half)
                  (mul_le_mul (hr_sub i) (hU i) (norm_nonneg _) (by positivity))
                  (by positivity) (by norm_num)
        have h6 : ‖ubar * rvAvg‖ ≤ (c₃ / N) * U := by
          have h2U : ∀ k, ‖v k‖ ≤ 2 * U := fun k ↦ by
            linarith [norm_sub_le (u k) ubar, hU k, hubar_le]
          calc ‖ubar * rvAvg‖
              = ‖ubar‖ * ‖rvAvg‖ := norm_mul _ _
            _ ≤ (1 / 2) * ((c₃ / N) * (2 * U)) :=
                mul_le_mul (hubar_le.trans hU_half) (havg_r_le v h2U) (norm_nonneg _) (by norm_num)
            _ = (c₃ / N) * U := by ring
        have h7 : ‖ubar * ruAvg‖ ≤ (1 / 2) * ((c₃ / N) * U) := by
          calc ‖ubar * ruAvg‖
              = ‖ubar‖ * ‖ruAvg‖ := norm_mul _ _
            _ ≤ (1 / 2) * ((c₃ / N) * U) :=
                mul_le_mul (hubar_le.trans hU_half) (havg_r_le u hU) (norm_nonneg _) (by norm_num)
        let s4 : ℂ := ubar * v i + ubar * Sv i + v i * Sv i + ubar * (((r i - 1 : ℝ) : ℂ) * u i)
        have htri1 := norm_sub_le (s4 - vSvAvg - ubar * rvAvg) (ubar * ruAvg)
        have htri2 := norm_sub_le (s4 - vSvAvg) (ubar * rvAvg)
        have htri3 := norm_sub_le s4 vSvAvg
        have htri4 := norm_add_le
          (ubar * v i + ubar * Sv i + v i * Sv i) (ubar * (((r i - 1 : ℝ) : ℂ) * u i))
        have htri5 := norm_add_le (ubar * v i + ubar * Sv i) (v i * Sv i)
        have htri6 := norm_add_le (ubar * v i) (ubar * Sv i)
        change ‖s4 - vSvAvg - ubar * rvAvg - ubar * ruAvg‖ ≤ _
        linarith [havg_vSv]
      have ht3 : ‖m * mid‖ ≤ 6 * U * Vmax + 2 * ((c₃ / N) * U) := by
        rw [norm_mul]
        exact (mul_le_mul hm_le hmid_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have ht4 : ‖m * (m + u i) * Z' i‖ ≤ 2 * B_Z := by
        rw [norm_mul, norm_mul]
        have hmu : ‖m + u i‖ ≤ 2 := by linarith [norm_add_le m (u i), hm_le, hU i, hU_le_1]
        have hm_mu : ‖m‖ * ‖m + u i‖ ≤ 2 := by nlinarith [norm_nonneg m, norm_nonneg (m + u i)]
        exact mul_le_mul hm_mu (hZ i) (norm_nonneg _) (by norm_num)
      have ht5 : ‖m * zAvg‖ ≤ 2 * B_Z := by
        rw [norm_mul]
        exact (mul_le_mul hm_le havg_Z (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      let r1 : ℂ := m ^ 2 * ubar * ((r i - 1 : ℝ) : ℂ)
      have ha1 := norm_add_le (r1 - m ^ 2 * ruAvg + m * mid - m * (m + u i) * Z' i) (m * zAvg)
      have ha2 := norm_sub_le (r1 - m ^ 2 * ruAvg + m * mid) (m * (m + u i) * Z' i)
      have ha3 := norm_add_le (r1 - m ^ 2 * ruAvg) (m * mid)
      have ha4 := norm_sub_le r1 (m ^ 2 * ruAvg)
      change ‖r1 - m ^ 2 * ruAvg + m * mid - m * (m + u i) * Z' i + m * zAvg‖ ≤ _
      linarith
    linarith
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ ‖v i‖)
  have hbi₀ := hv_bound i₀
  rw [← hi₀] at hbi₀
  have hVmax_bound : Vmax ≤ (16 / c₁) * (B_Z + (c₃ / N) * U) := by
    have h6U : 6 * U * Vmax ≤ (c₁ / 4) * Vmax := mul_le_mul_of_nonneg_right (by linarith) hVmax_nn
    have h4V : (c₁ / 4) * Vmax ≤ 4 * (B_Z + (c₃ / N) * U) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  exact fun i ↦ (hv_le_Vmax i).trans hVmax_bound

end FlatVariance

end ProbabilityTheory
end
