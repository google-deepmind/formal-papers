module

public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Germ.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Levin–Sidi $B^{(m)}$ Sequences and Shift-Invariant Germ Subfields

General and convergent Levin–Sidi recurrence sequence classes (`IsLevinSidiSeq`,
`IsConvergentLevinSidiSeq`), shift-invariant germ subfields of `Filter.Germ Filter.atTop ℝ`, the
canonical meromorphic-at-infinity subfield `meromorphicAtInfSubring`, linear-algebraic recurrence
extraction and algebraic closure $B^{(m_1)} + B^{(m_2)} \subseteq B^{(m_1 + m_2)}$ and
$B^{(m_1)} \cdot B^{(m_2)} \subseteq B^{(m_1 m_2)}$, and concrete sequence memberships.

## Main declarations

* `AsymptoticRecurrence.IsLevinSidiSeq`, `AsymptoticRecurrence.isLevinSidiSeq_iff_succ`,
  `AsymptoticRecurrence.germShift`, `AsymptoticRecurrence.IsShiftInvariantSubfield`,
  `AsymptoticRecurrence.IsGermRecurrent`: general Levin–Sidi class and germ-subfield recurrences.
* `AsymptoticRecurrence.isGermRecurrent_mono`,
  `AsymptoticRecurrence.isGermRecurrent_of_mem_finite_shiftInvariant`,
  `AsymptoticRecurrence.isGermRecurrent_add`, `AsymptoticRecurrence.isGermRecurrent_mul`:
  finite-dimensional extraction and algebraic closure over any shift-invariant germ subfield.
* `AsymptoticRecurrence.IsMeromorphicAtInfGerm`, `AsymptoticRecurrence.meromorphicAtInfSubring`,
  `AsymptoticRecurrence.IsConvergentLevinSidiSeq`,
  `AsymptoticRecurrence.isAsymptoticInvPow_eval_div`,
  `AsymptoticRecurrence.powerExp_mem_convergentLevinSidiSeq`,
  `AsymptoticRecurrence.cos_mem_convergentLevinSidiSeq`,
  `AsymptoticRecurrence.sin_mem_convergentLevinSidiSeq`,
  `AsymptoticRecurrence.rational_mem_convergentLevinSidiSeq`,
  `AsymptoticRecurrence.levinExample_mem_convergentLevinSidiSeq`: canonical subfield and examples.

## References

* David Levin, *Behaviour Preserving Extensions of Univariate and Bivariate Functions*,
  arXiv:2410.09423 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace AsymptoticRecurrence

open Filter Asymptotics
open scoped Polynomial Topology

private lemma tendsto_inv_natCast_zero : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun _ ↦ rfl)

/-! ### 1. Shift-invariant germ subfields and algebraic closure of $B^{(m)}$ -/

/-- The general Poincaré Levin–Sidi class $B^{(m)}$: sequences `a : ℕ → ℝ` eventually satisfying
`a (k + m) = ∑ i : Fin m, p i k * a (k + i)` with `IsAsymptoticInvPow (p i)`. -/
@[expose] def IsLevinSidiSeq (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ p : Fin m → ℕ → ℝ, (∀ i, IsAsymptoticInvPow (p i)) ∧
    ∀ᶠ k in Filter.atTop, a (k + m) = ∑ i : Fin m, p i k * a (k + i.val)

/-- Unfolding formula for `AsymptoticRecurrence.IsLevinSidiSeq`. -/
theorem isLevinSidiSeq_def (m : ℕ) (a : ℕ → ℝ) :
    IsLevinSidiSeq m a =
      ∃ p : Fin m → ℕ → ℝ, (∀ i, IsAsymptoticInvPow (p i)) ∧
        ∀ᶠ k in Filter.atTop, a (k + m) = ∑ i : Fin m, p i k * a (k + i.val) := rfl

/-- Characterization of `AsymptoticRecurrence.IsLevinSidiSeq`. -/
@[simp, grind =]
theorem isLevinSidiSeq_iff (m : ℕ) (a : ℕ → ℝ) :
    IsLevinSidiSeq m a ↔
      ∃ p : Fin m → ℕ → ℝ, (∀ i, IsAsymptoticInvPow (p i)) ∧
        ∀ᶠ k in Filter.atTop, a (k + m) = ∑ i : Fin m, p i k * a (k + i.val) := Iff.rfl

/-- Indexing bridge between zero-based `a (k + m) = ∑ i : Fin m, p i k * a (k + i)` and
one-based `a (k + m + 1) = ∑ i : Fin m, p i k * a (k + i + 1)`. -/
theorem isLevinSidiSeq_iff_succ (m : ℕ) (a : ℕ → ℝ) :
    IsLevinSidiSeq m a ↔
      ∃ p : Fin m → ℕ → ℝ, (∀ i, IsAsymptoticInvPow (p i)) ∧
        ∀ᶠ k in Filter.atTop, a (k + m + 1) = ∑ i : Fin m, p i k * a (k + (i.val + 1)) := by
  constructor
  · rintro ⟨p, hp, hrec⟩
    refine ⟨fun i k ↦ p i (k + 1), fun i ↦ (hp i).shift 1, ?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hrec] with k hk
    simpa only [add_right_comm, add_assoc] using hk
  · rintro ⟨p, hp, hrec⟩
    refine ⟨fun i k ↦ p i (k - 1), fun i ↦ (hp i).pred, ?_⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp hrec
    rw [eventually_atTop]
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    have hsub : ∀ i : Fin m, k - 1 + (i.val + 1) = k + i.val := fun i ↦ by omega
    simpa only [show k - 1 + m + 1 = k + m by omega, hsub] using hK (k - 1) (by omega)

/-- Forward shift ring endomorphism on `Filter.Germ (Filter.atTop : Filter ℕ) ℝ`. -/
@[expose] noncomputable def germShift :
    Filter.Germ (Filter.atTop : Filter ℕ) ℝ →+* Filter.Germ (Filter.atTop : Filter ℕ) ℝ where
  toFun g := g.compTendsto Nat.succ (Filter.tendsto_add_atTop_nat 1)
  map_one' := rfl
  map_mul' x y := Filter.Germ.inductionOn₂ x y fun _ _ ↦ rfl
  map_zero' := rfl
  map_add' x y := Filter.Germ.inductionOn₂ x y fun _ _ ↦ rfl

/-- Evaluation of `germShift` on the germ of a sequence `a : ℕ → ℝ`. -/
@[simp]
theorem germShift_coe (a : ℕ → ℝ) :
    germShift (a : Filter.Germ Filter.atTop ℝ) = (fun k ↦ a (k + 1)) := rfl

/-- Constant germs are fixed by `germShift`. -/
@[simp]
theorem germShift_const (c : ℝ) :
    germShift (c : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) = c := rfl

/-- Iterates of `germShift` on the germ of `a : ℕ → ℝ` shift the index by `n`. -/
@[simp]
theorem germShift_iterate_coe (n : ℕ) (a : ℕ → ℝ) :
    (germShift^[n]) (a : Filter.Germ Filter.atTop ℝ) = (fun k ↦ a (k + n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, germShift_coe]
    congr 1; ext k; rw [add_right_comm, add_assoc]

private lemma germShift_iterate_zero (n : ℕ) : (germShift^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma germShift_iterate_add (n : ℕ) (x y : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) :
    (germShift^[n]) (x + y) = (germShift^[n]) x + (germShift^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma germShift_iterate_mul (n : ℕ) (x y : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) :
    (germShift^[n]) (x * y) = (germShift^[n]) x * (germShift^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_mul]

private lemma germShift_iterate_sum {ι : Type*} (s : Finset ι)
    (f : ι → Filter.Germ (Filter.atTop : Filter ℕ) ℝ) (n : ℕ) :
    (germShift^[n]) (∑ i ∈ s, f i) = ∑ i ∈ s, (germShift^[n]) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, germShift_iterate_add, ih]

/-- A subring `F` of `Filter.Germ (Filter.atTop : Filter ℕ) ℝ` is a *shift-invariant germ
subfield* if `F` is a field (`IsField F`) and closed under `germShift`. -/
class IsShiftInvariantSubfield (F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)) : Prop where
  /-- Every nonzero element of `F` has a multiplicative inverse in `F`. -/
  isField : IsField F
  /-- `F` is closed under the forward shift `germShift`. -/
  shift_mem : ∀ ⦃x : Filter.Germ (Filter.atTop : Filter ℕ) ℝ⦄, x ∈ F → germShift x ∈ F

/-- A sequence `a : ℕ → ℝ` is `F`-recurrent of order `m` over `F` if `S^m [a]` is an
`F`-linear combination of `[a], S [a], …, S^(m-1) [a]` in `Filter.Germ Filter.atTop ℝ`. -/
@[expose] def IsGermRecurrent (F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ))
    (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ p : Fin m → F,
    (Filter.Germ.ofFun (fun k ↦ a (k + m)) : Filter.Germ Filter.atTop ℝ) =
      ∑ i : Fin m, (p i : Filter.Germ Filter.atTop ℝ) * Filter.Germ.ofFun (fun k ↦ a (k + i.val))

/-- Unfolding formula for `AsymptoticRecurrence.IsGermRecurrent`. -/
theorem isGermRecurrent_def (F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ))
    (m : ℕ) (a : ℕ → ℝ) :
    IsGermRecurrent F m a =
      ∃ p : Fin m → F,
        (Filter.Germ.ofFun (fun k ↦ a (k + m)) : Filter.Germ Filter.atTop ℝ) =
          ∑ i : Fin m,
            (p i : Filter.Germ Filter.atTop ℝ) * Filter.Germ.ofFun (fun k ↦ a (k + i.val)) := rfl

/-- Characterization of `AsymptoticRecurrence.IsGermRecurrent`. -/
@[simp, grind =]
theorem isGermRecurrent_iff (F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ))
    (m : ℕ) (a : ℕ → ℝ) :
    IsGermRecurrent F m a ↔
      ∃ p : Fin m → F,
        (Filter.Germ.ofFun (fun k ↦ a (k + m)) : Filter.Germ Filter.atTop ℝ) =
          ∑ i : Fin m,
            (p i : Filter.Germ Filter.atTop ℝ) * Filter.Germ.ofFun (fun k ↦ a (k + i.val)) :=
                Iff.rfl

private lemma germShift_iterate_mem {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    [hF : IsShiftInvariantSubfield F] (n : ℕ) {x : Filter.Germ (Filter.atTop : Filter ℕ) ℝ}
    (hx : x ∈ F) : (germShift^[n]) x ∈ F := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hF.shift_mem ih

/-- Order monotonicity for `IsGermRecurrent` over any shift-invariant germ subfield `F`. -/
theorem isGermRecurrent_mono {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    [hF : IsShiftInvariantSubfield F] {m₁ m₂ : ℕ} {a : ℕ → ℝ} (hm : m₁ ≤ m₂)
    (ha : IsGermRecurrent F m₁ a) : IsGermRecurrent F m₂ a := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · rcases ha with ⟨_, ha0⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at ha0
    refine ⟨0, ?_⟩
    have ha_shift : (Filter.Germ.ofFun (fun k ↦ a (k + m₂)) : Filter.Germ Filter.atTop ℝ) = 0 := by
      rw [← germShift_iterate_coe, ha0, germShift_iterate_zero]
    simp [ha_shift]
  · rcases ha with ⟨p, hp⟩
    let d : ℕ := m₂ - m₁
    have hshift : (Filter.Germ.ofFun (fun k ↦ a (k + m₂)) : Filter.Germ Filter.atTop ℝ) =
        ∑ i : Fin m₁, (germShift^[d] (p i : Filter.Germ Filter.atTop ℝ)) *
          Filter.Germ.ofFun (fun k ↦ a (k + (i.val + d))) := by
      have hlhs : (germShift^[d]) (Filter.Germ.ofFun (fun k ↦ a (k + m₁)) :
          Filter.Germ Filter.atTop ℝ) = Filter.Germ.ofFun (fun k ↦ a (k + m₂)) := by
        rw [← germShift_iterate_coe m₁ a, ← Function.iterate_add_apply, add_comm d m₁,
          show m₁ + d = m₂ by omega, germShift_iterate_coe]
      rw [← hlhs, congrArg (germShift^[d]) hp, germShift_iterate_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [germShift_iterate_mul, ← germShift_iterate_coe i.val a, ← Function.iterate_add_apply,
          add_comm d i.val, germShift_iterate_coe]
    let q : Fin m₂ → F := fun j ↦
      if hj : d ≤ j.val then ⟨(germShift^[d]) (p ⟨j.val - d, by omega⟩ : _),
        germShift_iterate_mem d (p _).property⟩ else 0
    refine ⟨q, ?_⟩
    rw [hshift]; symm
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m₂ ↦ ¬(d ≤ j.val)),
        (q j).val * Filter.Germ.ofFun (fun k ↦ a (k + j.val)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : ¬(d ≤ j.val) := (Finset.mem_filter.mp hj).2
        have hqj : (q j).val = 0 := by simp [q, hnot]
        rw [hqj, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m₂ ↦ d ≤ j.val),
      hzero, add_zero]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val - d, by omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      ext; have := congrArg Fin.val heq; dsimp at this; omega
    · intro i _
      refine ⟨⟨i.val + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; simp⟩
      change d ≤ i.val + d; omega
    · intro j hj
      have hjd : d ≤ j.val := (Finset.mem_filter.mp hj).2
      simp only [q, hjd, ↓reduceDIte, show j.val - d + d = j.val by omega]

/-- Linear-algebraic recurrence extraction: if `c : ℕ → ℝ` lies in a `germShift`-invariant
`F`-subspace `W` spanned by at most `m` vectors over a shift-invariant germ subfield `F`, then `c`
is `F`-recurrent of order `m`. -/
theorem isGermRecurrent_of_mem_finite_shiftInvariant
    {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)} [hF : IsShiftInvariantSubfield F]
    {m k : ℕ} (s : Fin k → Filter.Germ (Filter.atTop : Filter ℕ) ℝ) (hkm : k ≤ m)
    {W : Submodule F (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    (hW_le : W ≤ Submodule.span F (Set.range s))
    (hW_shift : ∀ g ∈ W, germShift g ∈ W) {c : ℕ → ℝ}
    (hc : (Filter.Germ.ofFun c : Filter.Germ Filter.atTop ℝ) ∈ W) : IsGermRecurrent F m c := by
  classical
  let _ : Field F := hF.isField.toField
  let S := Submodule.span F (Set.range s)
  let _ : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range s)
  have hc_iter : ∀ n : ℕ, (germShift^[n]) (Filter.Germ.ofFun c : Filter.Germ Filter.atTop ℝ) ∈ W :=
    fun n ↦ by induction n with
      | zero => exact hc
      | succ n ih => rw [Function.iterate_succ_apply']; exact hW_shift _ ih
  let v : Fin (m + 1) → S := fun j ↦
    ⟨(germShift^[j.val]) (Filter.Germ.ofFun c : Filter.Germ Filter.atTop ℝ), hW_le (hc_iter j.val)⟩
  have hfin_le : Module.finrank F S ≤ m :=
    calc Module.finrank F S ≤ (Set.range s).toFinset.card := finrank_span_le_card _
      _ = Fintype.card (Set.range s) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin k) := Fintype.card_range_le s
      _ = k := Fintype.card_fin k
      _ ≤ m := hkm
  have hnot_ind : ¬ LinearIndependent F v := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard; omega
  have hdep : ∃ (d : ℕ) (hd : d ≤ m),
      v ⟨d, Nat.lt_succ_of_le hd⟩ ∈
        Submodule.span F (Set.range fun i : Fin d ↦
          v ⟨i.val, Nat.lt_succ_of_le (le_trans i.isLt.le hd)⟩) := by
    by_contra hnone
    push Not at hnone
    have hli_n : ∀ n (hn : n ≤ m + 1),
        LinearIndependent F (fun i : Fin n ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hn⟩) := fun n ↦ by
      induction n with
      | zero => intro _; exact linearIndependent_empty_type
      | succ n ih =>
        intro hn
        have hn' : n ≤ m := Nat.lt_succ_iff.mp hn
        have hsnoc : (fun i : Fin (n + 1) ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hn⟩) =
            Fin.snoc (fun i : Fin n ↦ v ⟨i.val, lt_of_lt_of_le i.isLt (le_trans
                (Nat.le_succ n) hn)⟩)
              (v ⟨n, Nat.lt_succ_of_le hn'⟩) := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
        rw [hsnoc]
        exact (ih (le_trans (Nat.le_succ n) hn)).finSnoc (hnone n hn')
    exact hnot_ind (hli_n (m + 1) le_rfl)
  rcases hdep with ⟨d, hd, hmem⟩
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  have hrec_d : IsGermRecurrent F d c := ⟨q, by
    have hval := congrArg Subtype.val hq
    rw [Submodule.coe_sum] at hval
    simp only [v, germShift_iterate_coe, SetLike.val_smul, Algebra.smul_def,
      Algebra.coe_algebraMap_ofSubsemiring] at hval
    exact hval.symm⟩
  exact isGermRecurrent_mono hd hrec_d

private lemma germShift_smul_mem {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    [hF : IsShiftInvariantSubfield F] (W : Submodule F (Filter.Germ (Filter.atTop : Filter ℕ) ℝ))
    (c : F) {x : Filter.Germ (Filter.atTop : Filter ℕ) ℝ} (hx : germShift x ∈ W) :
    germShift (c • x) ∈ W := by
  have hsmul : germShift (c • x) =
      (⟨germShift (c : Filter.Germ Filter.atTop ℝ), hF.shift_mem c.property⟩ : F) • germShift x :=
          by
    change germShift ((c : Filter.Germ Filter.atTop ℝ) * x) =
      germShift (c : Filter.Germ Filter.atTop ℝ) * germShift x
    exact map_mul germShift _ _
  rw [hsmul]; exact W.smul_mem _ hx

private lemma span_germRecurrent_props {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    [hF : IsShiftInvariantSubfield F] {m : ℕ} {a : ℕ → ℝ} (ha : IsGermRecurrent F m a) :
    (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) ∈
        Submodule.span F (Set.range fun i : Fin m ↦
          (Filter.Germ.ofFun (fun k ↦ a (k + i.val)) : Filter.Germ Filter.atTop ℝ)) ∧
      ∀ g ∈ Submodule.span F (Set.range fun i : Fin m ↦
          (Filter.Germ.ofFun (fun k ↦ a (k + i.val)) : Filter.Germ Filter.atTop ℝ)),
        germShift g ∈ Submodule.span F (Set.range fun i : Fin m ↦
          (Filter.Germ.ofFun (fun k ↦ a (k + i.val)) : Filter.Germ Filter.atTop ℝ)) := by
  let s : Fin m → Filter.Germ Filter.atTop ℝ := fun i ↦ Filter.Germ.ofFun (fun k ↦ a (k + i.val))
  let W := Submodule.span F (Set.range s)
  rcases ha with ⟨p, hp⟩
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hp
      rw [show (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) = 0 from hp]; exact W.zero_mem
    · exact Submodule.subset_span ⟨⟨0, hm⟩, rfl⟩
  · intro g hg
    refine Submodule.span_induction (p := fun x _ ↦ germShift x ∈ W) ?_
      (by rw [map_zero]; exact W.zero_mem)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun c _ _ hx ↦ germShift_smul_mem W c hx) hg
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val + 1 < m
    · refine Submodule.subset_span ⟨⟨i.val + 1, hi⟩, ?_⟩
      simp only [s, germShift_coe]; congr 1; ext k; rw [add_assoc, add_comm 1]
    · have hsh : germShift (s i) = Filter.Germ.ofFun (fun k ↦ a (k + m)) := by
        simp only [s, germShift_coe]; congr 1; ext k; congr 1; omega
      rw [hsh, hp]
      exact W.sum_mem fun j _ ↦ W.smul_mem (p j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Sum closure for `IsGermRecurrent`. -/
theorem isGermRecurrent_add {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    [hF : IsShiftInvariantSubfield F] {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsGermRecurrent F m₁ a) (hb : IsGermRecurrent F m₂ b) :
    IsGermRecurrent F (m₁ + m₂) (a + b) := by
  let s₁ : Fin m₁ → Filter.Germ Filter.atTop ℝ := fun i ↦ Filter.Germ.ofFun (fun k ↦ a (k + i.val))
  let s₂ : Fin m₂ → Filter.Germ Filter.atTop ℝ := fun j ↦ Filter.Germ.ofFun (fun k ↦ b (k + j.val))
  let s : Fin (m₁ + m₂) → Filter.Germ Filter.atTop ℝ := Sum.elim s₁ s₂ ∘ finSumFinEquiv.symm
  have h1 := span_germRecurrent_props ha; have h2 := span_germRecurrent_props hb
  have hrange : Set.range s = Set.range s₁ ∪ Set.range s₂ := by
    ext x; simp only [s, Set.mem_range, Function.comp_apply, Set.mem_union]
    constructor
    · rintro ⟨k, rfl⟩; rcases finSumFinEquiv.symm k with i | j
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨finSumFinEquiv (Sum.inl i), by simp⟩
      · exact ⟨finSumFinEquiv (Sum.inr j), by simp⟩
  have hW_eq : Submodule.span F (Set.range s₁) ⊔ Submodule.span F (Set.range s₂) =
      Submodule.span F (Set.range s) := by rw [hrange, ← Submodule.span_union]
  refine isGermRecurrent_of_mem_finite_shiftInvariant s le_rfl hW_eq.le (fun g hg ↦ ?_) ?_
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hg
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h1.2 x hx))
      (Submodule.mem_sup_right (h2.2 y hy))
  · change (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) + Filter.Germ.ofFun b ∈ _
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1.1) (Submodule.mem_sup_right h2.1)

/-- Product closure for `IsGermRecurrent`. -/
theorem isGermRecurrent_mul {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    [hF : IsShiftInvariantSubfield F] {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsGermRecurrent F m₁ a) (hb : IsGermRecurrent F m₂ b) :
    IsGermRecurrent F (m₁ * m₂) (a * b) := by
  let s₁ : Fin m₁ → Filter.Germ Filter.atTop ℝ := fun i ↦ Filter.Germ.ofFun (fun k ↦ a (k + i.val))
  let s₂ : Fin m₂ → Filter.Germ Filter.atTop ℝ := fun j ↦ Filter.Germ.ofFun (fun k ↦ b (k + j.val))
  let s : Fin (m₁ * m₂) → Filter.Germ Filter.atTop ℝ :=
    (fun p : Fin m₁ × Fin m₂ ↦ s₁ p.1 * s₂ p.2) ∘ finProdFinEquiv.symm
  let W := Submodule.span F (Set.range s)
  have h1 := span_germRecurrent_props ha; have h2 := span_germRecurrent_props hb
  refine isGermRecurrent_of_mem_finite_shiftInvariant s le_rfl le_rfl (fun g hg ↦ ?_) ?_
  · refine Submodule.span_induction (p := fun x _ ↦ germShift x ∈ W) ?_
      (by rw [map_zero]; exact W.zero_mem)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun c _ _ hx ↦ germShift_smul_mem W c hx) hg
    rintro _ ⟨r, rfl⟩
    rcases hr : finProdFinEquiv.symm r with ⟨i, j⟩
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
      (h1.2 (s₁ i) (Submodule.subset_span ⟨i, rfl⟩))
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
      (h2.2 (s₂ j) (Submodule.subset_span ⟨j, rfl⟩))
    have hmul : germShift (s₁ i * s₂ j) =
        ∑ p : Fin m₁, ∑ q : Fin m₂, (α p * β q) • s (finProdFinEquiv (p, q)) := by
      rw [map_mul, ← hα, ← hβ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by
          dsimp only [s, Function.comp_apply]
          rw [finProdFinEquiv.symm_apply_apply]
          simp only [Algebra.smul_def, Algebra.coe_algebraMap_ofSubsemiring, Subring.coe_mul,
            s₁, s₂]; ring
    have hs_eq : s r = s₁ i * s₂ j := by dsimp only [s, Function.comp_apply]; rw [hr]
    rw [hs_eq, hmul]
    exact W.sum_mem fun p _ ↦ W.sum_mem fun q _ ↦
      W.smul_mem _ (Submodule.subset_span ⟨finProdFinEquiv (p, q), rfl⟩)
  · change (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) * Filter.Germ.ofFun b ∈ W
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · rcases ha with ⟨_, ha0⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at ha0
      rw [show (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) = 0 from ha0, zero_mul]
      exact W.zero_mem
    · rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
      · rcases hb with ⟨_, hb0⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hb0
        rw [show (Filter.Germ.ofFun b : Filter.Germ Filter.atTop ℝ) = 0 from hb0, mul_zero]
        exact W.zero_mem
      · refine Submodule.subset_span ⟨finProdFinEquiv (⟨0, hm₁⟩, ⟨0, hm₂⟩), ?_⟩
        dsimp only [s, Function.comp_apply]; rw [finProdFinEquiv.symm_apply_apply]; simp [s₁, s₂]

/-- A germ `g : Filter.Germ (Filter.atTop : Filter ℕ) ℝ` is *meromorphic at infinity* if either
`g = 0` or `g = [k ↦ k^r * f (k⁻¹)]` for `r : ℤ` and `f : ℝ → ℝ` analytic at `0` with `f 0 ≠ 0`. -/
@[expose] def IsMeromorphicAtInfGerm (g : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) : Prop :=
  g = 0 ∨ ∃ (r : ℤ) (f : ℝ → ℝ), AnalyticAt ℝ f 0 ∧ f 0 ≠ 0 ∧
    g = Filter.Germ.ofFun (fun k : ℕ ↦ (k : ℝ) ^ r * f ((k : ℝ)⁻¹))

/-- Unfolding formula for `AsymptoticRecurrence.IsMeromorphicAtInfGerm`. -/
theorem isMeromorphicAtInfGerm_def (g : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) :
    IsMeromorphicAtInfGerm g =
      (g = 0 ∨ ∃ (r : ℤ) (f : ℝ → ℝ), AnalyticAt ℝ f 0 ∧ f 0 ≠ 0 ∧
        g = Filter.Germ.ofFun (fun k : ℕ ↦ (k : ℝ) ^ r * f ((k : ℝ)⁻¹))) := rfl

/-- Unnormalized characterization of `IsMeromorphicAtInfGerm` without requiring `f 0 ≠ 0`. -/
theorem isMeromorphicAtInfGerm_iff_exists_analyticAt
    (g : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) :
    IsMeromorphicAtInfGerm g ↔
      ∃ (r : ℤ) (f : ℝ → ℝ), AnalyticAt ℝ f 0 ∧
        g = Filter.Germ.ofFun (fun k : ℕ ↦ (k : ℝ) ^ r * f ((k : ℝ)⁻¹)) := by
  constructor
  · rintro (rfl | ⟨r, f, hf, _, rfl⟩)
    · exact ⟨0, 0, analyticAt_const, Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by simp)⟩
    · exact ⟨r, f, hf, rfl⟩
  · rintro ⟨r, f, hf, rfl⟩
    by_cases hzero : ∀ᶠ u in 𝓝 (0 : ℝ), f u = 0
    · left
      rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
      filter_upwards [tendsto_inv_natCast_zero.eventually hzero] with k hk; simp [hk]
    · right
      obtain ⟨n, h, hhan, hh0, hfeq⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hzero
      refine ⟨r - (n : ℤ), h, hhan, hh0, Filter.Germ.coe_eq.mpr ?_⟩
      filter_upwards [tendsto_inv_natCast_zero.eventually hfeq, eventually_ge_atTop 1]
        with k hk1 hk2
      simp only [sub_zero, smul_eq_mul] at hk1
      rw [hk1, inv_pow, ← zpow_natCast, ← zpow_neg, ← mul_assoc,
        ← zpow_add₀ (by positivity : (k : ℝ) ≠ 0), sub_eq_add_neg]

/-- The canonical subring of germs meromorphic at infinity in `Filter.Germ Filter.atTop ℝ`. -/
noncomputable def meromorphicAtInfSubring : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ) where
  carrier := {g | IsMeromorphicAtInfGerm g}
  mul_mem' := by
    rintro _ _ (rfl | ⟨r₁, f₁, hf₁, h0₁, rfl⟩) hg₂
    · left; simp
    · rcases hg₂ with (rfl | ⟨r₂, f₂, hf₂, h0₂, rfl⟩)
      · left; simp
      · right
        refine ⟨r₁ + r₂, f₁ * f₂, hf₁.mul hf₂, mul_ne_zero h0₁ h0₂, Filter.Germ.coe_eq.mpr ?_⟩
        filter_upwards [eventually_ge_atTop 1] with k hk
        simp only [Pi.mul_apply, zpow_add₀ (by positivity : (k : ℝ) ≠ 0)]; ring
  one_mem' := Or.inr ⟨0, 1, analyticAt_const, one_ne_zero,
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by simp)⟩
  add_mem' := by
    intro g₁ g₂ hg₁ hg₂
    change IsMeromorphicAtInfGerm g₁ at hg₁; change IsMeromorphicAtInfGerm g₂ at hg₂
    change IsMeromorphicAtInfGerm (g₁ + g₂)
    rw [isMeromorphicAtInfGerm_iff_exists_analyticAt] at hg₁ hg₂ ⊢
    rcases hg₁ with ⟨r₁, f₁, hf₁, rfl⟩; rcases hg₂ with ⟨r₂, f₂, hf₂, rfl⟩
    let r : ℤ := max r₁ r₂; let n₁ : ℕ := (r - r₁).toNat; let n₂ : ℕ := (r - r₂).toNat
    refine ⟨r, fun u ↦ u ^ n₁ * f₁ u + u ^ n₂ * f₂ u,
      ((analyticAt_id.pow n₁).mul hf₁).add ((analyticAt_id.pow n₂).mul hf₂),
      Filter.Germ.coe_eq.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hpow1 : (k : ℝ) ^ r * ((k : ℝ)⁻¹ ^ n₁ * f₁ (k : ℝ)⁻¹) = (k : ℝ) ^ r₁ * f₁ (k : ℝ)⁻¹ := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hk0, ← sub_eq_add_neg,
        show r - (n₁ : ℤ) = r₁ by dsimp [n₁, r]; omega]
    have hpow2 : (k : ℝ) ^ r * ((k : ℝ)⁻¹ ^ n₂ * f₂ (k : ℝ)⁻¹) = (k : ℝ) ^ r₂ * f₂ (k : ℝ)⁻¹ := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hk0, ← sub_eq_add_neg,
        show r - (n₂ : ℤ) = r₂ by dsimp [n₂, r]; omega]
    simp only [mul_add, hpow1, hpow2]
  zero_mem' := Or.inl rfl
  neg_mem' := by
    rintro _ (rfl | ⟨r, f, hf, h0, rfl⟩)
    · left; simp
    · right; exact ⟨r, -f, hf.neg, neg_ne_zero.mpr h0, Filter.Germ.coe_eq.mpr
        (Eventually.of_forall fun k ↦ by simp [Pi.neg_apply])⟩

/-- Membership characterization for `AsymptoticRecurrence.meromorphicAtInfSubring`. -/
@[simp]
theorem mem_meromorphicAtInfSubring_iff (g : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) :
    g ∈ meromorphicAtInfSubring ↔ IsMeromorphicAtInfGerm g := Iff.rfl

/-- `meromorphicAtInfSubring` is a shift-invariant germ subfield of `Filter.Germ Filter.atTop ℝ`. -/
instance instIsShiftInvariantSubfieldMeromorphicAtInfSubring :
    IsShiftInvariantSubfield meromorphicAtInfSubring where
  isField :=
    { exists_pair_ne := ⟨0, 1, Subtype.coe_ne_coe.mp zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := by
        rintro ⟨g, hg⟩ hg0
        rcases hg with (rfl | ⟨r, f, hf, hf0, rfl⟩)
        · exact False.elim (hg0 rfl)
        · refine ⟨⟨Filter.Germ.ofFun (fun k : ℕ ↦ (k : ℝ) ^ (-r) * (f (k : ℝ)⁻¹)⁻¹),
            Or.inr ⟨-r, fun u ↦ (f u)⁻¹, hf.inv hf0, inv_ne_zero hf0, rfl⟩⟩, Subtype.ext ?_⟩
          refine Filter.Germ.coe_eq.mpr ?_
          filter_upwards [tendsto_inv_natCast_zero.eventually (hf.continuousAt.eventually_ne hf0),
            eventually_ge_atTop 1] with k hfk hk
          calc (k : ℝ) ^ r * f (k : ℝ)⁻¹ * ((k : ℝ) ^ (-r) * (f (k : ℝ)⁻¹)⁻¹)
              = ((k : ℝ) ^ r * (k : ℝ) ^ (-r)) * (f (k : ℝ)⁻¹ * (f (k : ℝ)⁻¹)⁻¹) := by ring
            _ = 1 := by rw [← zpow_add₀ (by positivity : (k : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
                mul_inv_cancel₀ hfk, mul_one] }
  shift_mem := by
    intro g hg
    rw [mem_meromorphicAtInfSubring_iff, isMeromorphicAtInfGerm_iff_exists_analyticAt] at hg ⊢
    rcases hg with ⟨r, f, hf, rfl⟩
    let ψ : ℝ → ℝ := fun u ↦ u / (1 + u)
    have hψ : AnalyticAt ℝ ψ (0 : ℝ) :=
      analyticAt_id.div (analyticAt_const.add analyticAt_id) (by norm_num)
    have hfψ : AnalyticAt ℝ (f ∘ ψ) (0 : ℝ) := hf.comp_of_eq hψ (by simp [ψ])
    have hpow : AnalyticAt ℝ (fun u : ℝ ↦ (1 + u) ^ r) (0 : ℝ) :=
      (analyticAt_const.add analyticAt_id).zpow (by norm_num)
    refine ⟨r, fun u ↦ (1 + u) ^ r * (f ∘ ψ) u, hpow.mul hfψ, Filter.Germ.coe_eq.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by push_cast; field_simp [hk0]
    have h2 : (((k + 1 : ℕ) : ℝ))⁻¹ = ψ ((k : ℝ)⁻¹) := by simp only [ψ]; push_cast; field_simp [hk0]
    simp only [Function.comp_apply]; rw [h2, h1, mul_zpow]; ring

/-- Every sequence whose germ lies in `meromorphicAtInfSubring` admits a Poincaré inverse-power
asymptotic expansion. -/
theorem isAsymptoticInvPow_of_mem_meromorphicAtInfSubring {p : ℕ → ℝ}
    (hp : (Filter.Germ.ofFun p : Filter.Germ Filter.atTop ℝ) ∈ meromorphicAtInfSubring) :
    IsAsymptoticInvPow p := by
  rw [mem_meromorphicAtInfSubring_iff, isMeromorphicAtInfGerm_iff_exists_analyticAt] at hp
  rcases hp with ⟨r, f, hf, hpeq⟩
  exact ((isAsymptoticInvPow_zpow r).mul (isAsymptoticInvPow_comp_inv_of_analyticAt hf)).congr
    (Filter.Germ.coe_eq.mp hpeq.symm)

/-- The convergent Levin–Sidi class $B^{(m)}_{\mathrm{conv}}$: sequences `a : ℕ → ℝ` satisfying an
order-`m` recurrence over `meromorphicAtInfSubring`. -/
@[expose] def IsConvergentLevinSidiSeq (m : ℕ) (a : ℕ → ℝ) : Prop :=
  IsGermRecurrent meromorphicAtInfSubring m a

/-- Unfolding formula for `AsymptoticRecurrence.IsConvergentLevinSidiSeq`. -/
theorem isConvergentLevinSidiSeq_def (m : ℕ) (a : ℕ → ℝ) :
    IsConvergentLevinSidiSeq m a = IsGermRecurrent meromorphicAtInfSubring m a := rfl

/-- Characterization of `AsymptoticRecurrence.IsConvergentLevinSidiSeq`. -/
@[simp, grind =]
theorem isConvergentLevinSidiSeq_iff (m : ℕ) (a : ℕ → ℝ) :
    IsConvergentLevinSidiSeq m a ↔ IsGermRecurrent meromorphicAtInfSubring m a := Iff.rfl

/-- Every convergent Levin–Sidi sequence of order `m` belongs to `IsLevinSidiSeq m`. -/
theorem IsConvergentLevinSidiSeq.isLevinSidiSeq {m : ℕ} {a : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m a) : IsLevinSidiSeq m a := by
  classical
  rcases ha with ⟨p, hp⟩
  let pSeq : Fin m → ℕ → ℝ := fun i ↦ Quotient.out (p i : Filter.Germ Filter.atTop ℝ)
  have hout : ∀ i : Fin m, (Filter.Germ.ofFun (pSeq i) : Filter.Germ Filter.atTop ℝ) =
      (p i : Filter.Germ Filter.atTop ℝ) := fun i ↦ Quotient.out_eq _
  refine ⟨pSeq, fun i ↦ isAsymptoticInvPow_of_mem_meromorphicAtInfSubring
    (by rw [hout i]; exact (p i).property), Filter.Germ.coe_eq.mp ?_⟩
  rw [hp]
  have h1 : ∀ i : Fin m, (p i : Filter.Germ Filter.atTop ℝ) *
      Filter.Germ.ofFun (fun k ↦ a (k + i.val)) =
      (Filter.Germ.coeRingHom Filter.atTop) (fun k ↦ pSeq i k * a (k + i.val)) := fun i ↦ by
    rw [← hout i]; rfl
  simp_rw [h1, ← map_sum (Filter.Germ.coeRingHom Filter.atTop), Filter.Germ.coe_coeRingHom]
  congr 1; ext k; simp

/-- Order monotonicity for `IsConvergentLevinSidiSeq`. -/
theorem IsConvergentLevinSidiSeq.mono {m₁ m₂ : ℕ} {a : ℕ → ℝ} (hm : m₁ ≤ m₂)
    (ha : IsConvergentLevinSidiSeq m₁ a) : IsConvergentLevinSidiSeq m₂ a :=
  isGermRecurrent_mono hm ha

/-- Sum closure for `IsConvergentLevinSidiSeq`. -/
theorem IsConvergentLevinSidiSeq.add {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m₁ a) (hb : IsConvergentLevinSidiSeq m₂ b) :
    IsConvergentLevinSidiSeq (m₁ + m₂) (a + b) := isGermRecurrent_add ha hb

/-- Product closure for `IsConvergentLevinSidiSeq`. -/
theorem IsConvergentLevinSidiSeq.mul {m₁ m₂ : ℕ} {a b : ℕ → ℝ}
    (ha : IsConvergentLevinSidiSeq m₁ a) (hb : IsConvergentLevinSidiSeq m₂ b) :
    IsConvergentLevinSidiSeq (m₁ * m₂) (a * b) := isGermRecurrent_mul ha hb

private lemma isGermRecurrent_one_of_mem {F : Subring (Filter.Germ (Filter.atTop : Filter ℕ) ℝ)}
    [hF : IsShiftInvariantSubfield F] {a : ℕ → ℝ}
    (ha : (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) ∈ F) : IsGermRecurrent F 1 a := by
  classical
  by_cases ha0 : (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) = 0
  · refine ⟨0, ?_⟩
    simp only [Fin.sum_univ_one, Pi.zero_apply, ZeroMemClass.coe_zero, zero_mul]
    rw [← germShift_coe, ha0, map_zero]
  · obtain ⟨y, hy⟩ := hF.isField.mul_inv_cancel (show (⟨_, ha⟩ : F) ≠ 0 by
      intro h; exact ha0 (congrArg Subtype.val h))
    refine ⟨fun _ ↦ ⟨germShift (Filter.Germ.ofFun a), hF.shift_mem ha⟩ * y, ?_⟩
    have hy' : (Filter.Germ.ofFun a : Filter.Germ Filter.atTop ℝ) * y.val = 1 :=
      congrArg Subtype.val hy
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, Subring.coe_mul]
    change germShift (Filter.Germ.ofFun a) =
      germShift (Filter.Germ.ofFun a) * y.val * Filter.Germ.ofFun a
    rw [mul_assoc, mul_comm y.val, hy', mul_one]

/-- Every power-exponential sequence `fun k : ℕ ↦ (k : ℝ) ^ α * Real.exp (c * (k : ℝ))` belongs
to `IsConvergentLevinSidiSeq 1`. -/
theorem powerExp_mem_convergentLevinSidiSeq (α c : ℝ) :
    IsConvergentLevinSidiSeq 1 (fun k : ℕ ↦ (k : ℝ) ^ α * Real.exp (c * (k : ℝ))) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp c * (1 + u) ^ α
  have hf_eq : f =ᶠ[𝓝 0] (fun u : ℝ ↦ Real.exp c * Real.exp (Real.log (1 + u) * α)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    simp only [f, Real.rpow_def_of_pos (by linarith [(abs_lt.mp hu).1] : 0 < 1 + u)]
  have hf_an : AnalyticAt ℝ f 0 :=
    (analyticAt_const.mul (((analyticAt_const.add analyticAt_id).log (by norm_num)).mul
      analyticAt_const).rexp').congr hf_eq.symm
  have hp_mem : (Filter.Germ.ofFun (fun k : ℕ ↦ f ((k : ℝ)⁻¹)) : Filter.Germ Filter.atTop ℝ) ∈
      meromorphicAtInfSubring := by
    rw [mem_meromorphicAtInfSubring_iff, isMeromorphicAtInfGerm_iff_exists_analyticAt]
    exact ⟨0, f, hf_an, Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by simp)⟩
  refine ⟨fun _ ↦ ⟨_, hp_mem⟩, ?_⟩
  simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]
  rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  simp only [f, Pi.mul_apply]
  rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) by push_cast; field_simp [hk0.ne'],
    Real.mul_rpow hk0.le (by positivity)]
  have hexp : Real.exp (c * ((k : ℝ) * (1 + (k : ℝ)⁻¹))) = Real.exp c * Real.exp (c * (k : ℝ)) := by
    rw [← Real.exp_add]; congr 1
    rw [show (k : ℝ) * (1 + (k : ℝ)⁻¹) = (k : ℝ) + 1 by field_simp [hk0.ne']]; ring
  rw [hexp]; ring

/-- Every power-exponential sequence belongs to `IsLevinSidiSeq 1`. -/
theorem powerExp_mem_isLevinSidiSeq (α c : ℝ) :
    IsLevinSidiSeq 1 (fun k : ℕ ↦ (k : ℝ) ^ α * Real.exp (c * (k : ℝ))) :=
  (powerExp_mem_convergentLevinSidiSeq α c).isLevinSidiSeq

private lemma const_mem_meromorphicAtInfSubring (a : ℝ) :
    (a : Filter.Germ (Filter.atTop : Filter ℕ) ℝ) ∈ meromorphicAtInfSubring := by
  rw [mem_meromorphicAtInfSubring_iff, isMeromorphicAtInfGerm_iff_exists_analyticAt]
  exact ⟨0, fun _ ↦ a, analyticAt_const,
    Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by simp)⟩

private lemma trig_mem_convergentLevinSidiSeq (om : ℝ) (a : ℕ → ℝ)
    (hrec : ∀ k, a (k + 2) = (-1 : ℝ) * a k + (2 * Real.cos om) * a (k + 1)) :
    IsConvergentLevinSidiSeq 2 a := by
  let p : Fin 2 → meromorphicAtInfSubring :=
    Fin.cons ⟨(-1 : ℝ), const_mem_meromorphicAtInfSubring (-1)⟩
      (Fin.cons ⟨2 * Real.cos om, const_mem_meromorphicAtInfSubring (2 * Real.cos om)⟩ finZeroElim)
  refine ⟨p, ?_⟩
  simp only [Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one, p, Fin.cons_zero]
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall hrec)

/-- Every cosine sequence `fun k : ℕ ↦ Real.cos (om * (k : ℝ) + phi)` belongs to
`IsConvergentLevinSidiSeq 2`. -/
theorem cos_mem_convergentLevinSidiSeq (om phi : ℝ) :
    IsConvergentLevinSidiSeq 2 (fun k : ℕ ↦ Real.cos (om * (k : ℝ) + phi)) :=
  trig_mem_convergentLevinSidiSeq om _ fun k ↦ by
    rw [show om * ((k + 2 : ℕ) : ℝ) + phi = (om * ((k + 1 : ℕ) : ℝ) + phi) + om by push_cast; ring,
      show om * (k : ℝ) + phi = (om * ((k + 1 : ℕ) : ℝ) + phi) - om by push_cast; ring,
      Real.cos_add, Real.cos_sub]; ring

/-- Every sine sequence `fun k : ℕ ↦ Real.sin (om * (k : ℝ) + phi)` belongs to
`IsConvergentLevinSidiSeq 2`. -/
theorem sin_mem_convergentLevinSidiSeq (om phi : ℝ) :
    IsConvergentLevinSidiSeq 2 (fun k : ℕ ↦ Real.sin (om * (k : ℝ) + phi)) :=
  trig_mem_convergentLevinSidiSeq om _ fun k ↦ by
    rw [show om * ((k + 2 : ℕ) : ℝ) + phi = (om * ((k + 1 : ℕ) : ℝ) + phi) + om by push_cast; ring,
      show om * (k : ℝ) + phi = (om * ((k + 1 : ℕ) : ℝ) + phi) - om by push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring

private lemma poly_mem_meromorphicAtInfSubring (R : ℝ[X]) :
    (Filter.Germ.ofFun (fun k : ℕ ↦ R.eval (k : ℝ)) : Filter.Germ Filter.atTop ℝ) ∈
      meromorphicAtInfSubring := by
  rw [mem_meromorphicAtInfSubring_iff, isMeromorphicAtInfGerm_iff_exists_analyticAt]
  let Rrev : ℝ[X] := ∑ j ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff (R.natDegree - j)) * Polynomial.X ^ j
  have heval : ∀ u : ℝ, Rrev.eval u =
      ∑ j ∈ Finset.range (R.natDegree + 1), R.coeff (R.natDegree - j) * u ^ j := fun u ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hRrev : AnalyticAt ℝ (fun u : ℝ ↦ Rrev.eval u) 0 :=
    (Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (analyticAt_id.pow j)).congr
      (Eventually.of_forall fun u ↦ (heval u).symm)
  refine ⟨(R.natDegree : ℤ), fun u ↦ Rrev.eval u, hRrev, Filter.Germ.coe_eq.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [Polynomial.eval_eq_sum_range, ← Finset.sum_range_reflect, heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, mul_left_comm, inv_pow, ← zpow_natCast (k : ℝ) j,
    ← zpow_neg (k : ℝ) j, ← zpow_add₀ hk0, ← sub_eq_add_neg,
    show (R.natDegree : ℤ) - (j : ℤ) = ↑(R.natDegree - j) by omega, zpow_natCast]

private lemma rational_mem_meromorphicAtInfSubring (P Q : ℝ[X]) (hQ : Q ≠ 0) :
    (Filter.Germ.ofFun (fun k : ℕ ↦ P.eval (k : ℝ) / Q.eval (k : ℝ)) :
      Filter.Germ Filter.atTop ℝ) ∈ meromorphicAtInfSubring := by
  have hQ_ne : (Filter.Germ.ofFun (fun k : ℕ ↦ Q.eval (k : ℝ)) :
      Filter.Germ Filter.atTop ℝ) ≠ 0 := by
    intro heq
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Filter.Germ.coe_eq.mp heq)
    let B : ℕ := max K (Finset.sup Q.roots.toFinset (fun x ↦ Nat.ceil x) + 1)
    have hle : B ≤ Finset.sup Q.roots.toFinset (fun x ↦ Nat.ceil x) := by
      have hsup := Finset.le_sup (f := fun x ↦ Nat.ceil x)
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr (hK B (le_max_left _ _))))
      simpa only [Nat.ceil_natCast] using hsup
    exact Nat.lt_irrefl B (lt_of_le_of_lt hle
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
  obtain ⟨y, hy⟩ := instIsShiftInvariantSubfieldMeromorphicAtInfSubring.isField.mul_inv_cancel
    (show (⟨_, poly_mem_meromorphicAtInfSubring Q⟩ : meromorphicAtInfSubring) ≠ 0 by
      intro h; exact hQ_ne (congrArg Subtype.val h))
  have hy_eq : y.val = Filter.Germ.ofFun (fun k : ℕ ↦ (Q.eval (k : ℝ))⁻¹) := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep y.val
    have hg' : (Filter.Germ.ofFun g : Filter.Germ Filter.atTop ℝ) = y.val := hg
    rw [← hg']; refine Filter.Germ.coe_eq.mpr ?_
    have hy1 : (Filter.Germ.ofFun (fun k : ℕ ↦ Q.eval (k : ℝ)) : Filter.Germ Filter.atTop ℝ) *
        (Filter.Germ.ofFun g : Filter.Germ Filter.atTop ℝ) = 1 := by
      rw [hg']; exact congrArg Subtype.val hy
    filter_upwards [Filter.Germ.coe_eq.mp hy1] with k hk
    exact eq_inv_of_mul_eq_one_right hk
  have hmul := meromorphicAtInfSubring.mul_mem (poly_mem_meromorphicAtInfSubring P) y.property
  convert hmul using 1
  rw [hy_eq, ← Filter.Germ.coe_mul]; rfl

/-- Every rational sequence `fun k : ℕ ↦ P.eval (k : ℝ) / Q.eval (k : ℝ)` with `Q ≠ 0`
satisfies `IsAsymptoticInvPow`. -/
theorem isAsymptoticInvPow_eval_div (P Q : ℝ[X]) (hQ : Q ≠ 0) :
    IsAsymptoticInvPow (fun k : ℕ ↦ P.eval (k : ℝ) / Q.eval (k : ℝ)) :=
  isAsymptoticInvPow_of_mem_meromorphicAtInfSubring (rational_mem_meromorphicAtInfSubring P Q hQ)

/-- Every rational sequence `fun k : ℕ ↦ P.eval (k : ℝ) / Q.eval (k : ℝ)` with `Q ≠ 0` belongs
to `IsConvergentLevinSidiSeq 1`. -/
theorem rational_mem_convergentLevinSidiSeq (P Q : ℝ[X]) (hQ : Q ≠ 0) :
    IsConvergentLevinSidiSeq 1 (fun k : ℕ ↦ P.eval (k : ℝ) / Q.eval (k : ℝ)) :=
  isGermRecurrent_one_of_mem (rational_mem_meromorphicAtInfSubring P Q hQ)

/-- Levin's benchmark sequence $5\cos(2k)/(k^2 + 1) + k^{3/2} \sin(k)$ belongs to
$B^{(4)}_{\mathrm{conv}}$ (and hence `IsLevinSidiSeq 4`). -/
theorem levinExample_mem_convergentLevinSidiSeq :
    IsConvergentLevinSidiSeq 4 (fun k : ℕ ↦
      5 * Real.cos (2 * (k : ℝ)) / ((k : ℝ) ^ 2 + 1) +
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sin (k : ℝ)) := by
  have hQ : (Polynomial.X ^ 2 + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
    have h0 := congrArg (Polynomial.eval 0) h; norm_num at h0
  have hrat := rational_mem_convergentLevinSidiSeq (Polynomial.C 5) (Polynomial.X ^ 2 + 1) hQ
  convert (hrat.mul (cos_mem_convergentLevinSidiSeq 2 0)).add
    ((powerExp_mem_convergentLevinSidiSeq (3 / 2) 0).mul (sin_mem_convergentLevinSidiSeq 1 0))
    using 1
  ext k
  simp only [Pi.add_apply, Pi.mul_apply, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, zero_mul, Real.exp_zero,
    mul_one, one_mul, add_zero]; ring

end AsymptoticRecurrence

end
