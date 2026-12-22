/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Interval.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Monotone Co-Design Problems, Implementations, Queries, and Intervals

This module formalizes the order-theoretic foundations of monotone co-design:
- `Order.DesignProblem F R`: monotone design problems from functionality poset `F` to resource
  poset `R` as subsets of `F × R` that are downward closed in `F` and upward closed in `R`
  (equivalently, upper sets of $F^{\mathrm{op}} \times R$), ordered by inclusion
  (`CompleteLattice`).
- Composition operations on design problems: identity `Order.DesignProblem.id`, series
  `Order.DesignProblem.series`, parallel `Order.DesignProblem.parallel`, feedback/trace
  `Order.DesignProblem.trace`, union (`⊔`, `⨆`), and intersection (`⊓`, `⨅`), together with
  monotonicity and algebraic laws.
- `Order.MDPI I F R`: monotone design problems with implementations `I`, providing map `prov` and
  requiring map `reqs`, with principal upper-set realization `Order.MDPI.toDesignProblem` and
  existential feasibility characterization `Order.MDPI.mem_toDesignProblem_iff`.
- Feasibility queries `Order.DesignProblem.minResources` and
  `Order.DesignProblem.maxFunctionalities` into upper sets.
- `Order.IntervalDP F R`: interval design problems
  $[\mathrm{dp}_{\mathrm{L}}, \mathrm{dp}_{\mathrm{U}}]$ with lifted composition operations and
  canonical embedding `Order.IntervalDP.ofDP`.

## Main definitions

- `Order.DesignProblem`, `Order.DesignProblem.orderIsoUpperSetDual`: monotone design problems
  and their canonical order isomorphism with `(UpperSet (Fᵒᵈ × R))ᵒᵈ`.
- `Order.DesignProblem.id`, `Order.DesignProblem.series`, `Order.DesignProblem.parallel`,
  `Order.DesignProblem.trace`: identity, series, parallel, and feedback trace operations.
- `Order.DesignProblem.minResources`, `Order.DesignProblem.maxFunctionalities`: resource and
  functionality feasibility queries.
- `Order.MDPI`, `Order.MDPI.principal`, `Order.MDPI.toDesignProblem`: monotone design problems
  with implementations and their induced design problems.
- `Order.IntervalDP`, `Order.IntervalDP.ofDP`, `Order.IntervalDP.series`,
  `Order.IntervalDP.parallel`, `Order.IntervalDP.trace`, `Order.IntervalDP.union`,
  `Order.IntervalDP.inter`: interval design problems and lifted operations.

## Main results

- `Order.DesignProblem.instCompleteLatticeDesignProblem`: complete-lattice structure on
  `Order.DesignProblem F R` under inclusion.
- `Order.DesignProblem.series_mono`, `Order.DesignProblem.series_assoc`,
  `Order.DesignProblem.series_id_left`, `Order.DesignProblem.series_id_right`,
  `Order.DesignProblem.parallel_mono`, `Order.DesignProblem.trace_mono`: monotonicity, unitality,
  and associativity laws for composition operators.
- `Order.DesignProblem.maxFunctionalities_antitone`: antitonicity of the functionality query into
  `UpperSet Fᵒᵈ`.
- `Order.MDPI.mem_toDesignProblem_iff`: existential feasibility characterization for MDPIs.
- `Order.IntervalDP.ofDP_series`, `Order.IntervalDP.ofDP_parallel`,
  `Order.IntervalDP.ofDP_trace`, `Order.IntervalDP.ofDP_union`,
  `Order.IntervalDP.ofDP_inter`: commutation of the diagonal embedding with lifted interval
  operations.

## References

* Andrea Censi, *A Mathematical Theory of Co-Design*, `arXiv:1512.08055`, 2015,
  `doi:10.48550/arxiv.1512.08055`.
* Brendan Fong and David I. Spivak, *An Invitation to Applied Category Theory: Seven Sketches in
  Compositionality*, Cambridge University Press, 2019, `doi:10.1017/9781108668804`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`, `MR1902334`.
* Yujun Huang, Marius Furter, Gioele Zardini, *On Composable and Parametric Uncertainty in
  Systems Co-Design*, arXiv:2504.02766 (2025) (source licensed under CC BY 4.0).

## Tags

co-design, design problem, upper set, complete lattice, interval design problem
-/

public section

open OrderDual Set

namespace Order

/-- A monotone design problem (DP) from functionality poset `F` to resource poset `R`,
representing feasible pairs `(f, r)` that are downward closed in functionalities `F` and upward
closed in resources `R` (equivalently, an upper set of $F^{\mathrm{op}} \times R$). -/
@[ext]
structure DesignProblem (F R : Type*) [PartialOrder F] [PartialOrder R] where
  /-- Underlying set of feasible `(functionality, resource)` pairs. -/
  carrier : Set (F × R)
  /-- Monotonicity: worse functionalities and better (larger) resources preserve feasibility. -/
  upper' : ∀ ⦃f₁ f₂ : F⦄ ⦃r₁ r₂ : R⦄,
    f₂ ≤ f₁ → r₁ ≤ r₂ → (f₁, r₁) ∈ carrier → (f₂, r₂) ∈ carrier

namespace DesignProblem

section Lattice

variable {F R : Type*} [PartialOrder F] [PartialOrder R]

instance : SetLike (DesignProblem F R) (F × R) where
  coe := DesignProblem.carrier
  coe_injective dp₁ dp₂ h := by cases dp₁; cases dp₂; congr

/-- Membership in `DesignProblem.mk s hs` reduces to membership in `s`. -/
@[simp]
theorem mem_mk {s : Set (F × R)} {hs} {x : F × R} : x ∈ mk s hs ↔ x ∈ s :=
  Iff.rfl

/-- Coercing `DesignProblem.mk s hs` to `Set (F × R)` recovers `s`. -/
@[simp, norm_cast]
theorem coe_mk {s : Set (F × R)} {hs} : ((mk s hs : DesignProblem F R) : Set (F × R)) = s :=
  rfl

/-- Feasibility monotonicity: if `(f₁, r₁)` is feasible in `dp`, `f₂ ≤ f₁`, and `r₁ ≤ r₂`, then
`(f₂, r₂)` is feasible in `dp`. -/
theorem monotone_mem (dp : DesignProblem F R) {f₁ f₂ : F} {r₁ r₂ : R}
    (hf : f₂ ≤ f₁) (hr : r₁ ≤ r₂) (h : (f₁, r₁) ∈ dp) : (f₂, r₂) ∈ dp :=
  dp.upper' hf hr h

/-- Inclusion ordering on design problems: `dp₁ ≤ dp₂ ↔ (dp₁ : Set (F × R)) ⊆ dp₂`. -/
instance : PartialOrder (DesignProblem F R) :=
  PartialOrder.lift (fun dp : DesignProblem F R ↦ (dp : Set (F × R))) SetLike.coe_injective

/-- Inclusion characterization of `dp₁ ≤ dp₂`. -/
theorem le_def {dp₁ dp₂ : DesignProblem F R} :
    dp₁ ≤ dp₂ ↔ (dp₁ : Set (F × R)) ⊆ dp₂ :=
  Iff.rfl

/-- Pointwise inclusion characterization of `dp₁ ≤ dp₂`. -/
theorem le_iff_forall {dp₁ dp₂ : DesignProblem F R} :
    dp₁ ≤ dp₂ ↔ ∀ f r, (f, r) ∈ dp₁ → (f, r) ∈ dp₂ :=
  ⟨fun h _ _ hfr ↦ h hfr, fun h ⟨_, _⟩ hfr ↦ h _ _ hfr⟩

instance : Max (DesignProblem F R) where
  max dp₁ dp₂ :=
    { carrier := dp₁ ∪ dp₂
      upper' := fun _ _ _ _ hf hr h ↦
        h.elim (fun h₁ ↦ Or.inl (dp₁.monotone_mem hf hr h₁))
          (fun h₂ ↦ Or.inr (dp₂.monotone_mem hf hr h₂)) }

instance : Min (DesignProblem F R) where
  min dp₁ dp₂ :=
    { carrier := dp₁ ∩ dp₂
      upper' := fun _ _ _ _ hf hr ⟨h₁, h₂⟩ ↦
        ⟨dp₁.monotone_mem hf hr h₁, dp₂.monotone_mem hf hr h₂⟩ }

instance : Top (DesignProblem F R) where
  top :=
    { carrier := univ
      upper' := fun _ _ _ _ _ _ _ ↦ mem_univ _ }

instance : Bot (DesignProblem F R) where
  bot :=
    { carrier := ∅
      upper' := fun _ _ _ _ _ _ h ↦ False.elim h }

instance : SupSet (DesignProblem F R) where
  sSup S :=
    { carrier := ⋃ dp ∈ S, (dp : Set (F × R))
      upper' := fun _ _ _ _ hf hr h ↦ by
        simp only [mem_iUnion, exists_prop] at h ⊢
        obtain ⟨dp, hdp, hmem⟩ := h
        exact ⟨dp, hdp, dp.monotone_mem hf hr hmem⟩ }

instance : InfSet (DesignProblem F R) where
  sInf S :=
    { carrier := ⋂ dp ∈ S, (dp : Set (F × R))
      upper' := fun _ _ _ _ hf hr h ↦ by
        simp only [mem_iInter] at h ⊢
        intro dp hdp
        exact dp.monotone_mem hf hr (h dp hdp) }

/-- Underlying set of the binary join `dp₁ ⊔ dp₂`. -/
@[simp, norm_cast]
theorem coe_sup (dp₁ dp₂ : DesignProblem F R) :
    ((dp₁ ⊔ dp₂ : DesignProblem F R) : Set (F × R)) = (dp₁ : Set (F × R)) ∪ dp₂ :=
  rfl

/-- Underlying set of the binary meet `dp₁ ⊓ dp₂`. -/
@[simp, norm_cast]
theorem coe_inf (dp₁ dp₂ : DesignProblem F R) :
    ((dp₁ ⊓ dp₂ : DesignProblem F R) : Set (F × R)) = (dp₁ : Set (F × R)) ∩ dp₂ :=
  rfl

/-- Underlying set of the top design problem `⊤`. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : DesignProblem F R) : Set (F × R)) = univ :=
  rfl

/-- Underlying set of the bottom design problem `⊥`. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : DesignProblem F R) : Set (F × R)) = ∅ :=
  rfl

/-- Underlying set of the supremum `sSup S`. -/
@[simp, norm_cast]
theorem coe_sSup (S : Set (DesignProblem F R)) :
    ((sSup S : DesignProblem F R) : Set (F × R)) = ⋃ dp ∈ S, (dp : Set (F × R)) :=
  rfl

/-- Underlying set of the infimum `sInf S`. -/
@[simp, norm_cast]
theorem coe_sInf (S : Set (DesignProblem F R)) :
    ((sInf S : DesignProblem F R) : Set (F × R)) = ⋂ dp ∈ S, (dp : Set (F × R)) :=
  rfl

instance : CompleteLattice (DesignProblem F R) :=
  SetLike.coe_injective.completeLattice _ .rfl .rfl coe_sup coe_inf coe_sSup coe_sInf
    coe_top coe_bot

/-- Membership in a binary join `dp₁ ⊔ dp₂`. -/
@[simp]
theorem mem_sup {dp₁ dp₂ : DesignProblem F R} {x : F × R} :
    x ∈ dp₁ ⊔ dp₂ ↔ x ∈ dp₁ ∨ x ∈ dp₂ :=
  Iff.rfl

/-- Membership in a binary meet `dp₁ ⊓ dp₂`. -/
@[simp]
theorem mem_inf {dp₁ dp₂ : DesignProblem F R} {x : F × R} :
    x ∈ dp₁ ⊓ dp₂ ↔ x ∈ dp₁ ∧ x ∈ dp₂ :=
  Iff.rfl

/-- Every pair belongs to the top design problem `⊤`. -/
@[simp]
theorem mem_top {x : F × R} : x ∈ (⊤ : DesignProblem F R) :=
  mem_univ x

/-- No pair belongs to the bottom design problem `⊥`. -/
@[simp]
theorem notMem_bot {x : F × R} : x ∉ (⊥ : DesignProblem F R) :=
  notMem_empty x

/-- Membership in `sSup S` holds iff the pair belongs to some `dp ∈ S`. -/
@[simp]
theorem mem_sSup {S : Set (DesignProblem F R)} {x : F × R} :
    x ∈ sSup S ↔ ∃ dp ∈ S, x ∈ dp := by
  change x ∈ ⋃ dp ∈ S, (dp : Set (F × R)) ↔ ∃ dp ∈ S, x ∈ dp
  simp only [mem_iUnion, exists_prop, SetLike.mem_coe]

/-- Membership in `sInf S` holds iff the pair belongs to every `dp ∈ S`. -/
@[simp]
theorem mem_sInf {S : Set (DesignProblem F R)} {x : F × R} :
    x ∈ sInf S ↔ ∀ dp ∈ S, x ∈ dp := by
  change x ∈ ⋂ dp ∈ S, (dp : Set (F × R)) ↔ ∀ dp ∈ S, x ∈ dp
  simp only [mem_iInter, SetLike.mem_coe]

/-- Membership in an indexed supremum `⨆ i, f i`. -/
@[simp]
theorem mem_iSup {ι : Sort*} {f : ι → DesignProblem F R} {x : F × R} :
    x ∈ (⨆ i, f i) ↔ ∃ i, x ∈ f i := by
  change x ∈ sSup (range f) ↔ ∃ i, x ∈ f i
  simp only [mem_sSup, mem_range, exists_exists_eq_and]

/-- Membership in an indexed infimum `⨅ i, f i`. -/
@[simp]
theorem mem_iInf {ι : Sort*} {f : ι → DesignProblem F R} {x : F × R} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by
  change x ∈ sInf (range f) ↔ ∀ i, x ∈ f i
  simp only [mem_sInf, mem_range, forall_exists_index, forall_apply_eq_imp_iff]

end Lattice

/-- Canonical order isomorphism between `DesignProblem F R` and `(UpperSet (Fᵒᵈ × R))ᵒᵈ`. -/
@[expose]
def orderIsoUpperSetDual (F R : Type*) [PartialOrder F] [PartialOrder R] :
    DesignProblem F R ≃o (UpperSet (Fᵒᵈ × R))ᵒᵈ where
  toFun dp := toDual
    { carrier := (fun p : Fᵒᵈ × R ↦ (ofDual p.1, p.2)) ⁻¹' (dp : Set (F × R))
      upper' := fun ⟨_, _⟩ ⟨_, _⟩ ⟨hf, hr⟩ hmem ↦ dp.monotone_mem hf hr hmem }
  invFun u :=
    { carrier :=
        (fun p : F × R ↦ (toDual p.1, p.2)) ⁻¹' ((ofDual u : UpperSet (Fᵒᵈ × R)) : Set _)
      upper' := fun _ _ _ _ hf hr hmem ↦ (ofDual u).upper ⟨hf, hr⟩ hmem }
  left_inv dp := by ext ⟨_, _⟩; rfl
  right_inv u := by ext ⟨_, _⟩; rfl
  map_rel_iff' := by
    intro dp₁ dp₂
    change ((fun p : Fᵒᵈ × R ↦ (ofDual p.1, p.2)) ⁻¹' (dp₁ : Set (F × R))) ⊆
      ((fun p : Fᵒᵈ × R ↦ (ofDual p.1, p.2)) ⁻¹' (dp₂ : Set (F × R))) ↔ dp₁ ≤ dp₂
    rw [le_def]
    exact ⟨fun h ⟨f, r⟩ hfr ↦ @h (toDual f, r) hfr, fun h ⟨_, _⟩ hfr ↦ h hfr⟩

/-- Membership characterization for `orderIsoUpperSetDual`. -/
@[simp]
theorem mem_ofDual_orderIsoUpperSetDual {F R : Type*} [PartialOrder F] [PartialOrder R]
    (dp : DesignProblem F R) {f : Fᵒᵈ} {r : R} :
    (f, r) ∈ ofDual (orderIsoUpperSetDual F R dp) ↔ (ofDual f, r) ∈ dp :=
  Iff.rfl

/-- Identity design problem on a poset `P`, where `(f, r)` is feasible iff `f ≤ r`. -/
@[expose]
def id (P : Type*) [PartialOrder P] : DesignProblem P P where
  carrier := { pr : P × P | pr.1 ≤ pr.2 }
  upper' := fun _ _ _ _ hf hr hle ↦ hf.trans (hle.trans hr)

/-- Membership in the identity design problem `id P` is equivalent to `p₁ ≤ p₂`. -/
@[simp]
theorem mem_id {P : Type*} [PartialOrder P] {p₁ p₂ : P} :
    (p₁, p₂) ∈ id P ↔ p₁ ≤ p₂ :=
  Iff.rfl

section Composition

variable {P Q R P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder P] [PartialOrder Q] [PartialOrder R]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Series composition `dp₁ ⨟ dp₂` of design problems `dp₁ : DesignProblem P Q` and
`dp₂ : DesignProblem Q R`. -/
@[expose]
def series (dp₁ : DesignProblem P Q) (dp₂ : DesignProblem Q R) : DesignProblem P R where
  carrier := { pr : P × R | ∃ q : Q, (pr.1, q) ∈ dp₁ ∧ (q, pr.2) ∈ dp₂ }
  upper' := fun _ _ _ _ hp hr ⟨q, h₁, h₂⟩ ↦
    ⟨q, dp₁.monotone_mem hp le_rfl h₁, dp₂.monotone_mem le_rfl hr h₂⟩

/-- Membership characterization for series composition `series dp₁ dp₂`. -/
@[simp]
theorem mem_series {dp₁ : DesignProblem P Q} {dp₂ : DesignProblem Q R} {p : P} {r : R} :
    (p, r) ∈ series dp₁ dp₂ ↔ ∃ q : Q, (p, q) ∈ dp₁ ∧ (q, r) ∈ dp₂ :=
  Iff.rfl

/-- Series composition is monotone in both arguments. -/
theorem series_mono {dp₁ dp₁' : DesignProblem P Q} {dp₂ dp₂' : DesignProblem Q R}
    (h₁ : dp₁ ≤ dp₁') (h₂ : dp₂ ≤ dp₂') :
    series dp₁ dp₂ ≤ series dp₁' dp₂' :=
  fun ⟨_, _⟩ ⟨q, hpq, hqr⟩ ↦ ⟨q, h₁ hpq, h₂ hqr⟩

/-- Left identity law for series composition. -/
@[simp]
theorem series_id_left (dp : DesignProblem P Q) : series (id P) dp = dp := by
  refine SetLike.coe_injective (Set.ext fun ⟨p, q⟩ ↦ ?_)
  simp only [SetLike.mem_coe, mem_series, mem_id]
  exact ⟨fun ⟨_, hpp', hp'q⟩ ↦ dp.monotone_mem hpp' le_rfl hp'q, fun hpq ↦ ⟨p, le_rfl, hpq⟩⟩

/-- Right identity law for series composition. -/
@[simp]
theorem series_id_right (dp : DesignProblem P Q) : series dp (id Q) = dp := by
  refine SetLike.coe_injective (Set.ext fun ⟨p, q⟩ ↦ ?_)
  simp only [SetLike.mem_coe, mem_series, mem_id]
  exact ⟨fun ⟨_, hpq', hq'q⟩ ↦ dp.monotone_mem le_rfl hq'q hpq', fun hpq ↦ ⟨q, hpq, le_rfl⟩⟩

/-- Series composition is associative. -/
theorem series_assoc {S : Type*} [PartialOrder S]
    (dp₁ : DesignProblem P Q) (dp₂ : DesignProblem Q R) (dp₃ : DesignProblem R S) :
    series (series dp₁ dp₂) dp₃ = series dp₁ (series dp₂ dp₃) := by
  refine SetLike.coe_injective (Set.ext fun ⟨p, s⟩ ↦ ?_)
  simp only [SetLike.mem_coe, mem_series]
  exact ⟨fun ⟨r, ⟨q, hpq, hqr⟩, hrs⟩ ↦ ⟨q, hpq, r, hqr, hrs⟩,
    fun ⟨q, hpq, r, hqr, hrs⟩ ↦ ⟨r, ⟨q, hpq, hqr⟩, hrs⟩⟩

/-- Parallel composition `dp₁ ⊗ dp₂` of design problems `dp₁ : DesignProblem P₁ Q₁` and
`dp₂ : DesignProblem P₂ Q₂`. -/
@[expose]
def parallel (dp₁ : DesignProblem P₁ Q₁) (dp₂ : DesignProblem P₂ Q₂) :
    DesignProblem (P₁ × P₂) (Q₁ × Q₂) where
  carrier := { pq | (pq.1.1, pq.2.1) ∈ dp₁ ∧ (pq.1.2, pq.2.2) ∈ dp₂ }
  upper' := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩ ⟨h₁, h₂⟩ ↦
    ⟨dp₁.monotone_mem hp₁ hq₁ h₁, dp₂.monotone_mem hp₂ hq₂ h₂⟩

/-- Curried membership characterization of `parallel`. -/
@[simp]
theorem mem_parallel {dp₁ : DesignProblem P₁ Q₁} {dp₂ : DesignProblem P₂ Q₂}
    {p₁ : P₁} {p₂ : P₂} {q₁ : Q₁} {q₂ : Q₂} :
    ((p₁, p₂), (q₁, q₂)) ∈ parallel dp₁ dp₂ ↔ (p₁, q₁) ∈ dp₁ ∧ (p₂, q₂) ∈ dp₂ :=
  Iff.rfl

/-- Uncurried membership characterization of `parallel`. -/
theorem mem_parallel_iff {dp₁ : DesignProblem P₁ Q₁} {dp₂ : DesignProblem P₂ Q₂}
    {p : P₁ × P₂} {q : Q₁ × Q₂} :
    (p, q) ∈ parallel dp₁ dp₂ ↔ (p.1, q.1) ∈ dp₁ ∧ (p.2, q.2) ∈ dp₂ :=
  Iff.rfl

/-- Parallel composition is monotone in both arguments. -/
theorem parallel_mono {dp₁ dp₁' : DesignProblem P₁ Q₁} {dp₂ dp₂' : DesignProblem P₂ Q₂}
    (h₁ : dp₁ ≤ dp₁') (h₂ : dp₂ ≤ dp₂') :
    parallel dp₁ dp₂ ≤ parallel dp₁' dp₂' :=
  fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨hdp₁, hdp₂⟩ ↦ ⟨h₁ hdp₁, h₂ hdp₂⟩

/-- Feedback (trace) operator `trace dp` on `dp : DesignProblem (P × R) (Q × R)`. -/
@[expose]
def trace (dp : DesignProblem (P × R) (Q × R)) : DesignProblem P Q where
  carrier := { pq : P × Q | ∃ r : R, ((pq.1, r), (pq.2, r)) ∈ dp }
  upper' := fun _ _ _ _ hp hq ⟨r, hr⟩ ↦
    ⟨r, dp.monotone_mem (Prod.mk_le_mk.2 ⟨hp, le_rfl⟩) (Prod.mk_le_mk.2 ⟨hq, le_rfl⟩) hr⟩

/-- Membership characterization for feedback trace `trace dp`. -/
@[simp]
theorem mem_trace {dp : DesignProblem (P × R) (Q × R)} {p : P} {q : Q} :
    (p, q) ∈ trace dp ↔ ∃ r : R, ((p, r), (q, r)) ∈ dp :=
  Iff.rfl

/-- Feedback (trace) is monotone. -/
theorem trace_mono {dp₁ dp₂ : DesignProblem (P × R) (Q × R)} (h : dp₁ ≤ dp₂) :
    trace dp₁ ≤ trace dp₂ :=
  fun ⟨_, _⟩ ⟨r, hr⟩ ↦ ⟨r, h hr⟩

end Composition

section Queries

variable {F R : Type*} [PartialOrder F] [PartialOrder R]

/-- Query fixing desired functionalities `f : F` and returning the upper set of feasible
resources in `R` (monotone into `UpperSet R`, where `U ≤ U' ↔ U' ⊆ U`). -/
@[expose]
def minResources (dp : DesignProblem F R) : F →o UpperSet R where
  toFun f :=
    { carrier := { r : R | (f, r) ∈ dp }
      upper' := fun _ _ hr hfr ↦ dp.monotone_mem le_rfl hr hfr }
  monotone' := fun _ _ hf _ hfr ↦ dp.monotone_mem hf le_rfl hfr

/-- Membership characterization for `minResources`. -/
@[simp]
theorem mem_minResources {dp : DesignProblem F R} {f : F} {r : R} :
    r ∈ dp.minResources f ↔ (f, r) ∈ dp :=
  Iff.rfl

/-- Underlying carrier characterization of `minResources`. -/
theorem coe_minResources (dp : DesignProblem F R) (f : F) :
    (dp.minResources f : Set R) = { r : R | (f, r) ∈ dp } :=
  rfl

/-- Query fixing available resources `r : R` and returning the inclusion-monotone upper set of
achievable functionalities in `(UpperSet Fᵒᵈ)ᵒᵈ` (antitone into `UpperSet Fᵒᵈ`). -/
@[expose]
def maxFunctionalities (dp : DesignProblem F R) : R →o (UpperSet Fᵒᵈ)ᵒᵈ where
  toFun r := toDual
    { carrier := { f : Fᵒᵈ | (ofDual f, r) ∈ dp }
      upper' := fun _ _ (hf : ofDual _ ≤ ofDual _) hfr ↦ dp.monotone_mem hf le_rfl hfr }
  monotone' := fun _ _ hr _ hfr ↦ dp.monotone_mem le_rfl hr hfr

/-- Membership characterization for `maxFunctionalities`. -/
@[simp]
theorem mem_maxFunctionalities {dp : DesignProblem F R} {r : R} {f : Fᵒᵈ} :
    f ∈ ofDual (dp.maxFunctionalities r) ↔ (ofDual f, r) ∈ dp :=
  Iff.rfl

/-- Fixing available resources `r` yields an antitone map `R → UpperSet Fᵒᵈ` under reverse-inclusion
ordering on `UpperSet Fᵒᵈ` (more resources yield a larger set of achievable functionalities). -/
theorem maxFunctionalities_antitone (dp : DesignProblem F R) :
    Antitone (fun r : R ↦ ofDual (dp.maxFunctionalities r)) :=
  fun _ _ hr ↦ dp.maxFunctionalities.monotone hr

end Queries

end DesignProblem

/-- A Monotone Design Problem with Implementation (MDPI) consists of an implementation type `I`,
a provided-functionality map `prov : I → F`, and a required-resource map `reqs : I → R`. -/
@[ext]
structure MDPI (I F R : Type*) where
  /-- Functionality provided by each implementation. -/
  prov : I → F
  /-- Resource required by each implementation. -/
  reqs : I → R

namespace MDPI

variable {I F R : Type*} [PartialOrder F] [PartialOrder R]

/-- Principal design problem generated by a single `(functionality, resource)` pair `(f, r)`. -/
@[expose]
def principal (f : F) (r : R) : DesignProblem F R where
  carrier := { p : F × R | p.1 ≤ f ∧ r ≤ p.2 }
  upper' := fun _ _ _ _ hf hr ⟨h₁, h₂⟩ ↦ ⟨hf.trans h₁, h₂.trans hr⟩

/-- Membership characterization for a principal design problem `principal f r`. -/
@[simp]
theorem mem_principal {f f' : F} {r r' : R} :
    (f', r') ∈ principal f r ↔ f' ≤ f ∧ r ≤ r' :=
  Iff.rfl

/-- The design problem induced by an MDPI via free choice (union) over all implementations. -/
@[expose]
def toDesignProblem (m : MDPI I F R) : DesignProblem F R :=
  ⨆ i : I, principal (m.prov i) (m.reqs i)

/-- Definitional expansion of `MDPI.toDesignProblem` as a supremum of principal problems. -/
theorem toDesignProblem_def (m : MDPI I F R) :
    m.toDesignProblem = ⨆ i : I, principal (m.prov i) (m.reqs i) :=
  rfl

/-- A pair `(f, r)` is feasible for the design problem induced by an MDPI `m` if and only if
some implementation `i : I` provides `f ≤ m.prov i` while requiring `m.reqs i ≤ r`. -/
@[simp]
theorem mem_toDesignProblem_iff (m : MDPI I F R) {f : F} {r : R} :
    (f, r) ∈ m.toDesignProblem ↔ ∃ i : I, f ≤ m.prov i ∧ m.reqs i ≤ r := by
  simp only [toDesignProblem, DesignProblem.mem_iSup, mem_principal]

end MDPI

/-- An interval of design problems $[\mathrm{dp}_{\mathrm{L}}, \mathrm{dp}_{\mathrm{U}}]$ with
pessimistic lower bound `fst` and optimistic upper bound `snd` (`fst ≤ snd`). -/
abbrev IntervalDP (F R : Type*) [PartialOrder F] [PartialOrder R] :=
  NonemptyInterval (DesignProblem F R)

namespace IntervalDP

/-- Canonical embedding of deterministic design problems into interval design problems via
`dp ↦ [dp, dp]`. -/
@[expose]
def ofDP (F R : Type*) [PartialOrder F] [PartialOrder R] :
    DesignProblem F R ↪ IntervalDP F R where
  toFun := NonemptyInterval.pure
  inj' := NonemptyInterval.pure_injective

section Ops

variable {F R P Q P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder F] [PartialOrder R]
  [PartialOrder P] [PartialOrder Q]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Lower bound of the diagonal embedding `ofDP F R dp`. -/
@[simp]
theorem fst_ofDP (dp : DesignProblem F R) : (ofDP F R dp).fst = dp :=
  rfl

/-- Upper bound of the diagonal embedding `ofDP F R dp`. -/
@[simp]
theorem snd_ofDP (dp : DesignProblem F R) : (ofDP F R dp).snd = dp :=
  rfl

/-- Lifted series composition on interval design problems. -/
@[expose]
def series (a : IntervalDP P Q) (b : IntervalDP Q R) : IntervalDP P R :=
  ⟨(DesignProblem.series a.fst b.fst, DesignProblem.series a.snd b.snd),
    DesignProblem.series_mono a.fst_le_snd b.fst_le_snd⟩

/-- Lower bound of lifted series composition `series a b`. -/
@[simp]
theorem fst_series (a : IntervalDP P Q) (b : IntervalDP Q R) :
    (series a b).fst = DesignProblem.series a.fst b.fst :=
  rfl

/-- Upper bound of lifted series composition `series a b`. -/
@[simp]
theorem snd_series (a : IntervalDP P Q) (b : IntervalDP Q R) :
    (series a b).snd = DesignProblem.series a.snd b.snd :=
  rfl

/-- Lifted parallel composition on interval design problems. -/
@[expose]
def parallel (a : IntervalDP P₁ Q₁) (b : IntervalDP P₂ Q₂) :
    IntervalDP (P₁ × P₂) (Q₁ × Q₂) :=
  ⟨(DesignProblem.parallel a.fst b.fst, DesignProblem.parallel a.snd b.snd),
    DesignProblem.parallel_mono a.fst_le_snd b.fst_le_snd⟩

/-- Lower bound of lifted parallel composition `parallel a b`. -/
@[simp]
theorem fst_parallel (a : IntervalDP P₁ Q₁) (b : IntervalDP P₂ Q₂) :
    (parallel a b).fst = DesignProblem.parallel a.fst b.fst :=
  rfl

/-- Upper bound of lifted parallel composition `parallel a b`. -/
@[simp]
theorem snd_parallel (a : IntervalDP P₁ Q₁) (b : IntervalDP P₂ Q₂) :
    (parallel a b).snd = DesignProblem.parallel a.snd b.snd :=
  rfl

/-- Lifted feedback (trace) on interval design problems. -/
@[expose]
def trace (a : IntervalDP (P × R) (Q × R)) : IntervalDP P Q :=
  ⟨(DesignProblem.trace a.fst, DesignProblem.trace a.snd),
    DesignProblem.trace_mono a.fst_le_snd⟩

/-- Lower bound of lifted feedback trace `trace a`. -/
@[simp]
theorem fst_trace (a : IntervalDP (P × R) (Q × R)) :
    (trace a).fst = DesignProblem.trace a.fst :=
  rfl

/-- Upper bound of lifted feedback trace `trace a`. -/
@[simp]
theorem snd_trace (a : IntervalDP (P × R) (Q × R)) :
    (trace a).snd = DesignProblem.trace a.snd :=
  rfl

/-- Lifted union (pointwise join) on interval design problems. -/
@[expose]
def union (a b : IntervalDP F R) : IntervalDP F R :=
  ⟨(a.fst ⊔ b.fst, a.snd ⊔ b.snd), sup_le_sup a.fst_le_snd b.fst_le_snd⟩

/-- Lower bound of lifted union `union a b`. -/
@[simp]
theorem fst_union (a b : IntervalDP F R) : (union a b).fst = a.fst ⊔ b.fst :=
  rfl

/-- Upper bound of lifted union `union a b`. -/
@[simp]
theorem snd_union (a b : IntervalDP F R) : (union a b).snd = a.snd ⊔ b.snd :=
  rfl

/-- Lifted intersection (pointwise meet) on interval design problems. -/
@[expose]
def inter (a b : IntervalDP F R) : IntervalDP F R :=
  ⟨(a.fst ⊓ b.fst, a.snd ⊓ b.snd), le_inf_iff.2 ⟨inf_le_of_left_le a.fst_le_snd,
    inf_le_of_right_le b.fst_le_snd⟩⟩

/-- Lower bound of lifted intersection `inter a b`. -/
@[simp]
theorem fst_inter (a b : IntervalDP F R) : (inter a b).fst = a.fst ⊓ b.fst :=
  rfl

/-- Upper bound of lifted intersection `inter a b`. -/
@[simp]
theorem snd_inter (a b : IntervalDP F R) : (inter a b).snd = a.snd ⊓ b.snd :=
  rfl

/-- The diagonal embedding `ofDP` commutes with series composition. -/
@[simp]
theorem ofDP_series (a : DesignProblem P Q) (b : DesignProblem Q R) :
    ofDP P R (DesignProblem.series a b) = series (ofDP P Q a) (ofDP Q R b) :=
  rfl

/-- The diagonal embedding `ofDP` commutes with parallel composition. -/
@[simp]
theorem ofDP_parallel (a : DesignProblem P₁ Q₁) (b : DesignProblem P₂ Q₂) :
    ofDP (P₁ × P₂) (Q₁ × Q₂) (DesignProblem.parallel a b) =
      parallel (ofDP P₁ Q₁ a) (ofDP P₂ Q₂ b) :=
  rfl

/-- The diagonal embedding `ofDP` commutes with feedback trace. -/
@[simp]
theorem ofDP_trace (a : DesignProblem (P × R) (Q × R)) :
    ofDP P Q (DesignProblem.trace a) = trace (ofDP (P × R) (Q × R) a) :=
  rfl

/-- The diagonal embedding `ofDP` commutes with binary join. -/
@[simp]
theorem ofDP_union (a b : DesignProblem F R) :
    ofDP F R (a ⊔ b) = union (ofDP F R a) (ofDP F R b) :=
  rfl

/-- The diagonal embedding `ofDP` commutes with binary meet. -/
@[simp]
theorem ofDP_inter (a b : DesignProblem F R) :
    ofDP F R (a ⊓ b) = inter (ofDP F R a) (ofDP F R b) :=
  rfl

end Ops

end IntervalDP

end Order

end
