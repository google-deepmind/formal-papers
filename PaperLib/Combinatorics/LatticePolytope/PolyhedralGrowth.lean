module

public import PaperLib.Combinatorics.LatticePolytope.PolyhedralSet
public import PaperLib.Combinatorics.LatticePolytope.SimplicialCone
public import PaperLib.RingTheory.PowerSeries.NRational
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive $\mathbb{N}$-Rationality of Polyhedral Growth Series

This module proves Benson's theorem (1983) constructively: for every polyhedral subset
$X \subseteq \mathbb{Z}^k$, its weighted spherical and ball generating series on $\mathbb{N}^k$
and its $\ell_1$ ball growth series on $\mathbb{Z}^k$ are $\mathbb{N}$-rational power series,
realized by explicit computable `PowerSeries.NRationalExpr` constructors verified under standard
Lean axioms.

## Main constructions

- `PolyhedralSet.HalfOpenCone.parallelepipedPoints`, `PolyhedralSet.HalfOpenCone.sliceAtOne`,
  `PolyhedralSet.polyhedralSliceDecomp`: fundamental parallelepiped enumeration and $t = 1$
  slicing into pairwise disjoint unambiguous linear sets (`PolyhedralSet.SliceLinearSet`).
- `PolyhedralSet.Desc.disjointify`, `PolyhedralSet.Desc.toLinearSets`: computable
  disjointification and congruence elimination on $\mathbb{N}^k$.
- `PolyhedralSet.Desc.weightedSphereNRational`, `PolyhedralSet.Desc.weightedBallNRational`,
  `PolyhedralSet.Desc.l1GrowthNRational`: computable $\mathbb{N}$-rational expressions realizing
  `PolyhedralSet.weightedSphereSeries`, `PolyhedralSet.weightedBallSeries`, and
  `PolyhedralSet.l1GrowthSeries`, establishing
  `PolyhedralSet.IsPolyhedral.isNRational_l1GrowthSeries`.

## References

* Alex Evetts, Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian
  groups*, arXiv:2410.18753 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PolyhedralSet

open PowerSeries

/-! ### 1. Fundamental Parallelepiped of a Half-Open Simplicial Cone -/

private theorem HalfOpenCone.rayQ_apply_ray {d : ℕ} (C : HalfOpenCone d)
    (i : Fin C.generators.length) (r : Fin d) : C.rayQ i r = (C.ray i r : ℚ) := by
  rw [HalfOpenCone.rayQ_apply, HalfOpenCone.ray_def]

private def HalfOpenCone.parallelepipedBound {d : ℕ} (C : HalfOpenCone d) : Fin d → ℕ :=
  fun r ↦ ∑ i : Fin C.generators.length, C.ray i r

private def HalfOpenCone.inParallelepipedBool {d : ℕ} (C : HalfOpenCone d) (q : Fin d → ℕ) :
    Bool :=
  match solveLinearQ C.rayQ (fun r ↦ (q r : ℚ)) with
  | none => false
  | some μ =>
    (List.finRange C.generators.length).all fun i ↦
      if C.isStrict i then decide (0 < μ i ∧ μ i ≤ 1) else decide (0 ≤ μ i ∧ μ i < 1)

/-- Computable, duplicate-free list of lattice points in the half-open fundamental parallelepiped
of a half-open cone `C`. -/
def HalfOpenCone.parallelepipedPoints {d : ℕ} (C : HalfOpenCone d) : List (Fin d → ℕ) :=
  (boxPoints C.parallelepipedBound).filter C.inParallelepipedBool

theorem HalfOpenCone.nodup_parallelepipedPoints {d : ℕ} (C : HalfOpenCone d) :
    C.parallelepipedPoints.Nodup :=
  (nodup_boxPoints C.parallelepipedBound).filter C.inParallelepipedBool

theorem HalfOpenCone.mem_parallelepipedPoints_iff {d : ℕ} {C : HalfOpenCone d}
    (hC : C.IsSimplicial) (q : Fin d → ℕ) :
    q ∈ C.parallelepipedPoints ↔
      ∃ μ : Fin C.generators.length → ℚ,
        (∀ i, if C.isStrict i then 0 < μ i ∧ μ i ≤ 1 else 0 ≤ μ i ∧ μ i < 1) ∧
        (fun r ↦ (q r : ℚ)) = ∑ i, μ i • C.rayQ i := by
  simp only [HalfOpenCone.parallelepipedPoints, List.mem_filter, mem_boxPoints]
  have hli : LinearIndependent ℚ C.rayQ := C.isSimplicial_def ▸ hC
  constructor
  · rintro ⟨_, hfilt⟩
    simp only [HalfOpenCone.inParallelepipedBool] at hfilt
    cases hsol : solveLinearQ C.rayQ (fun r ↦ (q r : ℚ)) with
    | none => simp [hsol] at hfilt
    | some μ =>
      simp only [hsol, List.all_eq_true] at hfilt
      refine ⟨μ, fun i ↦ ?_, (solveLinearQ_sound hsol).symm⟩
      have hi := hfilt i (List.mem_finRange i)
      cases hs : C.isStrict i <;> simp_all
  · rintro ⟨μ, hμ, hq⟩
    refine ⟨fun r ↦ ?_, ?_⟩
    · have hle : (q r : ℚ) ≤ (C.parallelepipedBound r : ℚ) := by
        have hqr : (q r : ℚ) = ∑ i, μ i * (C.ray i r : ℚ) := by
          have h := congrFun hq r
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HalfOpenCone.rayQ_apply_ray]
            using h
        rw [hqr]; simp only [HalfOpenCone.parallelepipedBound, Nat.cast_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hμle : μ i ≤ 1 := by
          have hi := hμ i; cases hs : C.isStrict i <;> simp [hs] at hi <;> linarith
        simpa using mul_le_mul_of_nonneg_right hμle (Nat.cast_nonneg (C.ray i r))
      exact_mod_cast hle
    · have hsol := solveLinearQ_complete hli hq.symm
      simp only [HalfOpenCone.inParallelepipedBool, hsol, List.all_eq_true]
      intro i _
      have hi := hμ i
      cases hs : C.isStrict i
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi ⊢; exact hi
      · simp only [hs, ↓reduceIte, decide_eq_true_eq] at hi ⊢; exact hi

theorem HalfOpenCone.unique_parallelepiped_decomp {d : ℕ} {C : HalfOpenCone d}
    (hC : C.IsSimplicial) (x : Fin d → ℕ) :
    (fun r ↦ (x r : ℚ)) ∈ C.toSet ↔
      ∃ q ∈ C.parallelepipedPoints, ∃ a : Fin C.generators.length → ℕ,
        x = q + ∑ i, a i • C.ray i := by
  constructor
  · intro hx
    rw [HalfOpenCone.mem_toSet] at hx
    rcases hx with ⟨c, hc, hx_eq⟩
    have hc' : ∀ i, if C.isStrict i then 0 < c i else 0 ≤ c i := fun i ↦ by
      rw [HalfOpenCone.isStrict_def]; exact hc i
    let a : Fin C.generators.length → ℕ := fun i ↦
      if C.isStrict i then Int.toNat (⌈c i⌉ - 1) else Int.toNat ⌊c i⌋
    let μ : Fin C.generators.length → ℚ := fun i ↦ c i - (a i : ℚ)
    have hμ : ∀ i, if C.isStrict i then 0 < μ i ∧ μ i ≤ 1 else 0 ≤ μ i ∧ μ i < 1 := by
      intro i; have hci := hc' i
      cases hs : C.isStrict i
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hci ⊢
        have ha_cast : (a i : ℚ) = (⌊c i⌋ : ℚ) := by
          simp only [a, hs, Bool.false_eq_true, ↓reduceIte]
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hci)
        simp only [μ, ha_cast]
        exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (c i)]⟩
      · simp only [hs, ↓reduceIte] at hci ⊢
        have hce_nn : (0 : ℤ) ≤ ⌈c i⌉ - 1 := by have := Int.ceil_pos.mpr hci; omega
        have ha_cast : (a i : ℚ) = (⌈c i⌉ : ℚ) - 1 := by
          simp only [a, hs, ↓reduceIte]
          exact_mod_cast Int.toNat_of_nonneg hce_nn
        simp only [μ, ha_cast]
        exact ⟨by linarith [Int.ceil_lt_add_one (c i)], by linarith [Int.le_ceil (c i)]⟩
    have hxr : ∀ r, (x r : ℚ) = ∑ i, c i * (C.ray i r : ℚ) := fun r ↦ by
      have h := congrFun hx_eq r
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HalfOpenCone.rayQ_apply_ray] using h
    have hsum_le : ∀ r, (∑ i, a i * C.ray i r) ≤ x r := fun r ↦ by
      have hle : (∑ i, (a i : ℚ) * (C.ray i r : ℚ)) ≤ (x r : ℚ) := by
        rw [hxr r]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hμnn : 0 ≤ μ i := by
          have hi := hμ i; cases hs : C.isStrict i <;> simp [hs] at hi <;> linarith
        exact mul_le_mul_of_nonneg_right (by simp only [μ] at hμnn; linarith) (Nat.cast_nonneg _)
      exact_mod_cast hle
    let q : Fin d → ℕ := fun r ↦ x r - ∑ i, a i * C.ray i r
    have hq_rat : (fun r ↦ (q r : ℚ)) = ∑ i, μ i • C.rayQ i := funext fun r ↦ by
      simp only [q, Nat.cast_sub (hsum_le r), Nat.cast_sum, Nat.cast_mul, hxr r, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, HalfOpenCone.rayQ_apply_ray, μ]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ⟨q, (C.mem_parallelepipedPoints_iff hC q).mpr ⟨μ, hμ, hq_rat⟩, a, funext fun r ↦ ?_⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q]
    exact (Nat.sub_add_cancel (hsum_le r)).symm
  · rintro ⟨q, hq, a, rfl⟩
    rcases (C.mem_parallelepipedPoints_iff hC q).mp hq with ⟨μ, hμ, hq_rat⟩
    rw [HalfOpenCone.mem_toSet]
    refine ⟨fun i ↦ μ i + (a i : ℚ), fun i ↦ ?_, funext fun r ↦ ?_⟩
    · rw [← HalfOpenCone.isStrict_def]
      have hi := hμ i; have ha : (0 : ℚ) ≤ (a i : ℚ) := Nat.cast_nonneg _
      cases hs : C.isStrict i <;> simp [hs] at hi ⊢ <;> linarith
    · have hqr := congrFun hq_rat r
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        HalfOpenCone.rayQ_apply_ray, Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hqr ⊢
      rw [hqr, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem HalfOpenCone.lattice_decomp_unique {d : ℕ} {C : HalfOpenCone d} (hC : C.IsSimplicial)
    {q₁ q₂ : Fin d → ℕ} (hq₁ : q₁ ∈ C.parallelepipedPoints) (hq₂ : q₂ ∈ C.parallelepipedPoints)
    {a₁ a₂ : Fin C.generators.length → ℕ}
    (heq : q₁ + ∑ i, a₁ i • C.ray i = q₂ + ∑ i, a₂ i • C.ray i) : q₁ = q₂ ∧ a₁ = a₂ := by
  rcases (C.mem_parallelepipedPoints_iff hC q₁).mp hq₁ with ⟨μ₁, hμ₁, hq₁_eq⟩
  rcases (C.mem_parallelepipedPoints_iff hC q₂).mp hq₂ with ⟨μ₂, hμ₂, hq₂_eq⟩
  have hsum_eq : ∑ i, (μ₁ i + (a₁ i : ℚ)) • C.rayQ i = ∑ i, (μ₂ i + (a₂ i : ℚ)) • C.rayQ i := by
    funext r
    have hr := congrFun heq r
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
    have hrq : (q₁ r : ℚ) + ∑ i, (a₁ i : ℚ) * (C.ray i r : ℚ) =
        (q₂ r : ℚ) + ∑ i, (a₂ i : ℚ) * (C.ray i r : ℚ) := by exact_mod_cast hr
    have h1 := congrFun hq₁_eq r; have h2 := congrFun hq₂_eq r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HalfOpenCone.rayQ_apply_ray]
      at h1 h2 ⊢
    rw [h1, h2] at hrq
    have hsplit : ∀ (μ : Fin C.generators.length → ℚ) (a : Fin C.generators.length → ℕ),
        ∑ i, (μ i + (a i : ℚ)) * (C.ray i r : ℚ) =
          (∑ i, μ i * (C.ray i r : ℚ)) + ∑ i, (a i : ℚ) * (C.ray i r : ℚ) := fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hsplit]; exact hrq
  have hcoeff := hC.unique_coeff hsum_eq
  have ha : a₁ = a₂ := funext fun i ↦ by
    have hi := congrFun hcoeff i; have h1 := hμ₁ i; have h2 := hμ₂ i
    have hdiff : -1 < (a₁ i : ℚ) - (a₂ i : ℚ) ∧ (a₁ i : ℚ) - (a₂ i : ℚ) < 1 := by
      cases hs : C.isStrict i <;> simp [hs] at h1 h2 <;> constructor <;> linarith
    have hint : (-1 : ℤ) < (a₁ i : ℤ) - (a₂ i : ℤ) ∧ (a₁ i : ℤ) - (a₂ i : ℤ) < 1 :=
      ⟨by exact_mod_cast hdiff.1, by exact_mod_cast hdiff.2⟩
    omega
  refine ⟨?_, ha⟩
  subst ha; funext r; have hr := congrFun heq r; simp only [Pi.add_apply] at hr; omega

/-! ### 2. Unambiguous Linear Sets and $t = 1$ Slicing -/

/-- A linear set `base + ℕ · periods` in `ℕ^k`. -/
structure SliceLinearSet (k : ℕ) : Type where
  /-- Base point in `ℕ^k`. -/
  base : Fin k → ℕ
  /-- List of period vectors in `ℕ^k`. -/
  periods : List (Fin k → ℕ)

/-- Evaluate a linear set at nonnegative integer multiplicity coordinates. -/
def SliceLinearSet.eval {k : ℕ} (L : SliceLinearSet k) (c : Fin L.periods.length → ℕ) :
    Fin k → ℕ :=
  L.base + ∑ i, c i • L.periods[i.val]

theorem SliceLinearSet.eval_def {k : ℕ} (L : SliceLinearSet k) (c : Fin L.periods.length → ℕ) :
    L.eval c = L.base + ∑ i, c i • L.periods[i.val] := by rfl

/-- Subset of `ℕ^k` cut out by a linear set. -/
def SliceLinearSet.toSet {k : ℕ} (L : SliceLinearSet k) : Set (Fin k → ℕ) :=
  Set.range L.eval

theorem SliceLinearSet.toSet_def {k : ℕ} (L : SliceLinearSet k) :
    L.toSet = Set.range L.eval := by rfl

@[simp]
theorem SliceLinearSet.mem_toSet {k : ℕ} {L : SliceLinearSet k} {x : Fin k → ℕ} :
    x ∈ L.toSet ↔ ∃ c : Fin L.periods.length → ℕ, L.eval c = x := by rfl

/-- A linear set is unambiguous when its period vectors are `ℚ`-linearly independent. -/
def SliceLinearSet.IsUnambiguous {k : ℕ} (L : SliceLinearSet k) : Prop :=
  LinearIndependent ℚ (fun i : Fin L.periods.length ↦ (fun j : Fin k ↦ (L.periods[i.val] j : ℚ)))

theorem SliceLinearSet.isUnambiguous_def {k : ℕ} (L : SliceLinearSet k) :
    L.IsUnambiguous = LinearIndependent ℚ
      (fun i : Fin L.periods.length ↦ (fun j : Fin k ↦ (L.periods[i.val] j : ℚ))) := by rfl

theorem SliceLinearSet.IsUnambiguous.eval_injective {k : ℕ} {L : SliceLinearSet k}
    (hL : L.IsUnambiguous) : Function.Injective L.eval := by
  intro c₁ c₂ heq
  have hli : LinearIndependent ℚ
      (fun i : Fin L.periods.length ↦ (fun j : Fin k ↦ (L.periods[i.val] j : ℚ))) :=
    L.isUnambiguous_def ▸ hL
  have hsum : ∑ i, (c₁ i : ℚ) • (fun j ↦ (L.periods[i.val] j : ℚ)) =
      ∑ i, (c₂ i : ℚ) • (fun j ↦ (L.periods[i.val] j : ℚ)) := funext fun j ↦ by
    have hj := congrFun heq j
    simp only [SliceLinearSet.eval_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hj ⊢
    exact_mod_cast (show ∑ i : Fin L.periods.length, c₁ i * L.periods[i.val] j =
      ∑ i : Fin L.periods.length, c₂ i * L.periods[i.val] j by omega)
  have hrat := Fintype.linearIndependent_iffₛ.mp hli (fun i ↦ (c₁ i : ℚ)) (fun i ↦ (c₂ i : ℚ)) hsum
  funext i; exact_mod_cast hrat i

theorem SliceLinearSet.IsUnambiguous.period_ne_zero {k : ℕ} {L : SliceLinearSet k}
    (hL : L.IsUnambiguous) {p : Fin k → ℕ} (hp : p ∈ L.periods) : p ≠ 0 := fun h0 ↦ by
  rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
  have hli : LinearIndependent ℚ (fun i : Fin L.periods.length ↦
      (fun j : Fin k ↦ (L.periods[i.val] j : ℚ))) := L.isUnambiguous_def ▸ hL
  exact hli.ne_zero ⟨idx, hidx⟩ (funext fun j ↦ by simp [h0])

/-- Slice a half-open cone `C` in `ℚ^{k+1}` at `t = 1` (first coordinate equal to `1`), yielding
a computable list of linear sets in `ℕ^k`. -/
def HalfOpenCone.sliceAtOne {k : ℕ} (C : HalfOpenCone (k + 1)) : List (SliceLinearSet k) :=
  let freePeriods : List (Fin k → ℕ) :=
    (C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map (fun g ↦ Fin.tail g.1)
  let unitRays : List (Fin k → ℕ) :=
    (C.generators.filter (fun g ↦ decide (g.1 0 = 1))).map (fun g ↦ Fin.tail g.1)
  C.parallelepipedPoints.flatMap fun q ↦
    if q 0 = 1 then [⟨Fin.tail q, freePeriods⟩]
    else if q 0 = 0 then unitRays.map (fun u ↦ ⟨Fin.tail q + u, freePeriods⟩)
    else []

private theorem isUnambiguous_freePeriods {k : ℕ} {C : HalfOpenCone (k + 1)}
    (hC : C.IsSimplicial) (b : Fin k → ℕ) :
    (SliceLinearSet.mk b
      ((C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map
        (fun g ↦ Fin.tail g.1))).IsUnambiguous := by
  rw [SliceLinearSet.isUnambiguous_def]
  have hli : LinearIndependent ℚ C.rayQ := C.isSimplicial_def ▸ hC
  rcases HalfOpenCone.filter_indices_bijection C.generators (fun g ↦ decide (g.1 0 = 0)) with
    ⟨f, hf_inj, hf_get, hf_mem⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let l := C.generators.filter (fun g ↦ decide (g.1 0 = 0))
  have hlen : (l.map (fun g ↦ Fin.tail g.1)).length = l.length := List.length_map _
  let g' : Fin l.length → ℚ := fun j ↦ g (finCongr hlen.symm j)
  have hsum_full : ∑ j : Fin l.length, g' j • C.rayQ (f j) = 0 := by
    funext r
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        HalfOpenCone.rayQ_apply_ray]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : C.ray (f j) 0 = 0 := by
        rw [HalfOpenCone.ray_def]
        exact decide_eq_true_eq.mp ((hf_mem (f j)).mpr ⟨j, rfl⟩)
      simp [h0]
    · have hr' := congrFun hg r'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr' ⊢
      rw [← hr']
      refine (Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) fun x _ ↦ ?_).symm
      simp only [g', HalfOpenCone.rayQ_apply_ray, HalfOpenCone.ray_def, List.getElem_map]
      have hget := hf_get (finCongr hlen x)
      simp only [l, finCongr_apply, Fin.val_cast] at hget ⊢
      rw [hget]; rfl
  have hcomp : LinearIndependent ℚ (fun j : Fin l.length ↦ C.rayQ (f j)) := hli.comp f hf_inj
  have hzero := Fintype.linearIndependent_iff.mp hcomp g' hsum_full (finCongr hlen i)
  simpa [g'] using hzero

theorem HalfOpenCone.isUnambiguous_sliceAtOne {k : ℕ} {C : HalfOpenCone (k + 1)}
    (hC : C.IsSimplicial) : ∀ L ∈ C.sliceAtOne, L.IsUnambiguous := by
  intro L hL
  simp only [HalfOpenCone.sliceAtOne, List.mem_flatMap] at hL
  rcases hL with ⟨q, _, hqL⟩
  split_ifs at hqL
  · simp only [List.mem_singleton] at hqL; subst hqL; exact isUnambiguous_freePeriods hC _
  · rcases List.mem_map.mp hqL with ⟨u, _, rfl⟩; exact isUnambiguous_freePeriods hC _
  · simp at hqL

/-- Helper: relate sums over the `0`-head filtered periods to sums over `C.generators`. -/
private theorem sum_freePeriods_eq {k : ℕ} (C : HalfOpenCone (k + 1))
    (a : Fin C.generators.length → ℕ) (h0 : ∀ i, C.ray i 0 ≠ 0 → a i = 0)
    (f₀ : Fin (C.generators.filter (fun g ↦ decide (g.1 0 = 0))).length →
      Fin C.generators.length)
    (hf₀_inj : Function.Injective f₀)
    (hf₀_get : ∀ i, (C.generators.filter (fun g ↦ decide (g.1 0 = 0)))[i.val] =
      C.generators[(f₀ i).val])
    (hf₀_mem : ∀ j, decide (C.generators[j.val].1 0 = 0) = true ↔ ∃ i, f₀ i = j)
    (r : Fin k) :
    let l₀ := C.generators.filter (fun g ↦ decide (g.1 0 = 0))
    let hlen₀ : (l₀.map (fun g ↦ Fin.tail g.1)).length = l₀.length := List.length_map _
    ∑ i : Fin C.generators.length, a i * C.ray i r.succ =
      ∑ j : Fin (l₀.map (fun g ↦ Fin.tail g.1)).length,
        a (f₀ (finCongr hlen₀ j)) * (l₀.map (fun g ↦ Fin.tail g.1))[j.val] r := by
  intro l₀ hlen₀
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f₀))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hf₀_inj h)]
    refine Finset.sum_equiv (finCongr hlen₀.symm) (fun _ ↦ by simp) fun j _ ↦ ?_
    simp only [List.getElem_map, HalfOpenCone.ray_def]
    have hgj := hf₀_get j
    simp only [l₀, finCongr_apply, Fin.val_cast] at hgj ⊢
    rw [hgj]; rfl
  · intro i _ hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
    have hne : C.ray i 0 ≠ 0 := fun hz ↦
      hi ((hf₀_mem i).mp (by rw [HalfOpenCone.ray_def] at hz; simp [hz]))
    simp [h0 i hne]

/-- Lift coefficients on the `0`-head filtered periods to `Fin C.generators.length → ℕ`. -/
private theorem lift_freePeriods_coeffs {k : ℕ} (C : HalfOpenCone (k + 1))
    (c : Fin ((C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map
      (fun g ↦ Fin.tail g.1)).length → ℕ) :
    ∃ aFree : Fin C.generators.length → ℕ,
      (∀ i, C.ray i 0 ≠ 0 → aFree i = 0) ∧
      (∑ i : Fin C.generators.length, aFree i * C.ray i 0 = 0) ∧
      ∀ r : Fin k, ∑ i : Fin C.generators.length, aFree i * C.ray i r.succ =
        ∑ j : Fin ((C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map
          (fun g ↦ Fin.tail g.1)).length,
          c j * ((C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map
            (fun g ↦ Fin.tail g.1))[j.val] r := by
  classical
  rcases HalfOpenCone.filter_indices_bijection C.generators (fun g ↦ decide (g.1 0 = 0)) with
    ⟨f₀, hf₀_inj, hf₀_get, hf₀_mem⟩
  let l₀ := C.generators.filter (fun g ↦ decide (g.1 0 = 0))
  have hlen₀ : (l₀.map (fun g ↦ Fin.tail g.1)).length = l₀.length := List.length_map _
  let aFree : Fin C.generators.length → ℕ := fun i ↦
    if h : ∃ j, f₀ j = i then c (finCongr hlen₀.symm (Classical.choose h)) else 0
  have haFree_zero : ∀ i, C.ray i 0 ≠ 0 → aFree i = 0 := fun i hi ↦ by
    have hnot : ¬ ∃ j, f₀ j = i := fun hex ↦
      hi (by rw [HalfOpenCone.ray_def]; exact decide_eq_true_eq.mp ((hf₀_mem i).mpr hex))
    simp [aFree, hnot]
  refine ⟨aFree, haFree_zero, Finset.sum_eq_zero fun i _ ↦ by
      by_cases h0 : C.ray i 0 = 0 <;> [simp [h0]; simp [haFree_zero i h0]], fun r ↦ ?_⟩
  rw [sum_freePeriods_eq C aFree haFree_zero f₀ hf₀_inj hf₀_get hf₀_mem r]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hex : ∃ j', f₀ j' = f₀ (finCongr hlen₀ j) := ⟨finCongr hlen₀ j, rfl⟩
  have hch : Classical.choose hex = finCongr hlen₀ j := hf₀_inj (Classical.choose_spec hex)
  have hv : aFree (f₀ (finCongr hlen₀ j)) = c j := by
    simp only [aFree, hex, ↓reduceDIte, hch]
    exact congrArg c (Equiv.symm_apply_apply (finCongr hlen₀) j)
  rw [hv]

private theorem sliceAtOne_piece_decomp {k : ℕ} {C : HalfOpenCone (k + 1)}
    {q : Fin (k + 1) → ℕ} {L : SliceLinearSet k}
    (hqL : L ∈ (if q 0 = 1 then
        [⟨Fin.tail q, (C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map
          (fun g ↦ Fin.tail g.1)⟩]
      else if q 0 = 0 then
        ((C.generators.filter (fun g ↦ decide (g.1 0 = 1))).map (fun g ↦ Fin.tail g.1)).map
          (fun u ↦ ⟨Fin.tail q + u,
            (C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map (fun g ↦ Fin.tail g.1)⟩)
      else []))
    {y : Fin k → ℕ} (hy : y ∈ L.toSet) :
    ∃ a : Fin C.generators.length → ℕ,
      Fin.cons (α := fun _ ↦ ℕ) 1 y = q + ∑ i, a i • C.ray i ∧
      (q 0 = 1 → L = ⟨Fin.tail q,
        (C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map (fun g ↦ Fin.tail g.1)⟩) ∧
      (q 0 = 0 → ∃ i₀ : Fin C.generators.length,
        C.ray i₀ 0 = 1 ∧ a i₀ = 1 ∧ (∀ j, j ≠ i₀ → C.ray j 0 ≠ 0 → a j = 0) ∧
        L = ⟨Fin.tail q + Fin.tail (C.ray i₀),
          (C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map (fun g ↦ Fin.tail g.1)⟩) := by
  split_ifs at hqL with hq1 hq0
  · simp only [List.mem_singleton] at hqL; subst hqL
    rcases hy with ⟨c, rfl⟩
    rcases lift_freePeriods_coeffs C c with ⟨aFree, _, hsum0, hsumTail⟩
    refine ⟨aFree, funext fun r ↦ Fin.cases ?_ (fun r' ↦ ?_) r, fun _ ↦ rfl, fun h ↦ by omega⟩
    · simp [hq1, hsum0]
    · simp only [Fin.cons_succ, SliceLinearSet.eval_def, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Fin.tail]; rw [hsumTail r']
  · rcases List.mem_map.mp hqL with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hu with ⟨g, hg, rfl⟩
    rcases List.mem_filter.mp hg with ⟨hg_mem, hg1⟩
    rcases List.getElem_of_mem hg_mem with ⟨idx, hidx, rfl⟩
    rcases hy with ⟨c, rfl⟩
    rcases lift_freePeriods_coeffs C c with ⟨aFree, haFree_zero, hsum0, hsumTail⟩
    let i₀ : Fin C.generators.length := ⟨idx, hidx⟩
    let a : Fin C.generators.length → ℕ := fun i ↦ aFree i + if i = i₀ then 1 else 0
    have hi₀_ray : C.ray i₀ 0 = 1 := by rw [HalfOpenCone.ray_def]; exact decide_eq_true_eq.mp hg1
    refine ⟨a, funext fun r ↦ Fin.cases ?_ (fun r' ↦ ?_) r, fun h ↦ by omega, fun _ ↦
      ⟨i₀, hi₀_ray, by simp [a, haFree_zero i₀ (by omega)],
        fun j hne hj0 ↦ by simp [a, haFree_zero j hj0, hne],
        by simp [HalfOpenCone.ray_def, i₀]⟩⟩
    · simp [hq0, a, add_mul, Finset.sum_add_distrib, hsum0, hi₀_ray]
    · simp only [Fin.cons_succ, SliceLinearSet.eval_def, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Fin.tail, a, add_mul, Finset.sum_add_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsumTail r']; simp only [HalfOpenCone.ray_def, i₀]; omega
  · simp at hqL

private theorem pairwise_flatMap_disjoint {α β γ : Type*} {l : List α} {f : α → List β}
    {S : β → Set γ} (hl : l.Nodup)
    (hinner : ∀ a ∈ l, (f a).Pairwise (fun b₁ b₂ ↦ Disjoint (S b₁) (S b₂)))
    (houter : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ →
      ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, Disjoint (S b₁) (S b₂)) :
    (l.flatMap f).Pairwise (fun b₁ b₂ ↦ Disjoint (S b₁) (S b₂)) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl; rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hinner a (by simp), ih hl.2 (fun x hx ↦ hinner x (by simp [hx]))
      (fun x hx y hy hxy ↦ houter x (by simp [hx]) y (by simp [hy]) hxy), fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    rcases List.mem_flatMap.mp hb₂ with ⟨a₂, ha₂, hb₂⟩
    exact houter a (by simp) a₂ (by simp [ha₂]) (fun h ↦ hl.1 (h ▸ ha₂)) b₁ hb₁ b₂ hb₂

theorem HalfOpenCone.pairwise_disjoint_sliceAtOne {k : ℕ} {C : HalfOpenCone (k + 1)}
    (hC : C.IsSimplicial) :
    C.sliceAtOne.Pairwise (fun L₁ L₂ ↦ Disjoint L₁.toSet L₂.toSet) := by
  let freePeriods : List (Fin k → ℕ) :=
    (C.generators.filter (fun g ↦ decide (g.1 0 = 0))).map (fun g ↦ Fin.tail g.1)
  let unitList := C.generators.filter (fun g ↦ decide (g.1 0 = 1))
  let unitRays : List (Fin k → ℕ) := unitList.map (fun g ↦ Fin.tail g.1)
  have hunit_nodup : unitRays.Nodup := by
    rcases HalfOpenCone.filter_indices_bijection C.generators (fun g ↦ decide (g.1 0 = 1)) with
      ⟨f₁, hf₁_inj, hf₁_get, hf₁_mem⟩
    have hlen₁ : unitRays.length = unitList.length := List.length_map _
    rw [List.nodup_iff_injective_getElem]; intro i j hij
    have hli : LinearIndependent ℚ C.rayQ := C.isSimplicial_def ▸ hC
    have hray1 : ∀ t : Fin unitRays.length, C.ray (f₁ (finCongr hlen₁ t)) 0 = 1 := fun t ↦ by
      rw [HalfOpenCone.ray_def]
      exact decide_eq_true_eq.mp ((hf₁_mem _).mpr ⟨finCongr hlen₁ t, rfl⟩)
    have hray_eq : C.rayQ (f₁ (finCongr hlen₁ i)) = C.rayQ (f₁ (finCongr hlen₁ j)) := funext fun r ↦
      Fin.cases (by rw [HalfOpenCone.rayQ_apply_ray, HalfOpenCone.rayQ_apply_ray, hray1 i, hray1 j])
        (fun r' ↦ by
          simp only [unitRays, unitList, List.getElem_map] at hij
          have hti := hf₁_get (finCongr hlen₁ i); have htj := hf₁_get (finCongr hlen₁ j)
          simp only [unitList, finCongr_apply, Fin.val_cast] at hti htj
          have htr := congrFun hij r'; rw [hti, htj] at htr
          simp only [HalfOpenCone.rayQ_apply_ray, HalfOpenCone.ray_def, Fin.tail] at htr ⊢
          exact_mod_cast htr) r
    exact (finCongr hlen₁).injective (hf₁_inj (hli.injective hray_eq))
  refine pairwise_flatMap_disjoint C.nodup_parallelepipedPoints ?_ ?_
  · intro q hq
    split_ifs with hq1 hq0
    · exact List.pairwise_singleton _ _
    · rw [List.pairwise_map]
      refine hunit_nodup.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne ↦
        Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
      have hmk : ∀ u ∈ unitRays, SliceLinearSet.mk (Fin.tail q + u) freePeriods ∈
          (if q 0 = 1 then [⟨Fin.tail q, freePeriods⟩]
            else if q 0 = 0 then unitRays.map (fun u ↦ ⟨Fin.tail q + u, freePeriods⟩)
            else []) := fun u hu ↦ by
        simp only [↓reduceIte, hq0]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      rcases sliceAtOne_piece_decomp (hmk u₁ hu₁) hy₁ with ⟨a₁, heq₁, _, h0₁⟩
      rcases sliceAtOne_piece_decomp (hmk u₂ hu₂) hy₂ with ⟨a₂, heq₂, _, h0₂⟩
      rcases C.lattice_decomp_unique hC hq hq (heq₁.symm.trans heq₂) with ⟨_, rfl⟩
      rcases h0₁ hq0 with ⟨i₁, hi₁, ha₁, ha₀, heqL₁⟩
      rcases h0₂ hq0 with ⟨i₂, hi₂, ha₂, _, heqL₂⟩
      have hi_eq : i₁ = i₂ := by
        by_contra hneq; have := ha₀ i₂ (Ne.symm hneq) (by omega); omega
      subst hi_eq
      have hb := congrArg SliceLinearSet.base (heqL₁.trans heqL₂.symm)
      apply hne; funext r; have hr := congrFun hb r; simp only [Pi.add_apply] at hr; omega
    · exact List.Pairwise.nil
  · intro q₁ hq₁ q₂ hq₂ hne L₁ hL₁ L₂ hL₂
    rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases sliceAtOne_piece_decomp hL₁ hy₁ with ⟨a₁, heq₁, _, _⟩
    rcases sliceAtOne_piece_decomp hL₂ hy₂ with ⟨a₂, heq₂, _, _⟩
    exact hne (C.lattice_decomp_unique hC hq₁ hq₂ (heq₁.symm.trans heq₂)).1

theorem HalfOpenCone.toSet_sliceAtOne {k : ℕ} {C : HalfOpenCone (k + 1)} (hC : C.IsSimplicial) :
    (⋃ L ∈ C.sliceAtOne, L.toSet) =
      {y : Fin k → ℕ | (fun r ↦ (Fin.cons (α := fun _ ↦ ℕ) 1 y r : ℚ)) ∈ C.toSet} := by
  ext y
  simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨L, hL, hy⟩
    rcases List.mem_flatMap.mp hL with ⟨q, hq, hqL⟩
    rcases sliceAtOne_piece_decomp hqL hy with ⟨a, heq, _, _⟩
    exact (C.unique_parallelepiped_decomp hC (Fin.cons (α := fun _ ↦ ℕ) 1 y)).mpr ⟨q, hq, a, heq⟩
  · intro hy
    rcases (C.unique_parallelepiped_decomp hC (Fin.cons (α := fun _ ↦ ℕ) 1 y)).mp hy with
      ⟨q, hq, a, heq⟩
    rcases HalfOpenCone.filter_indices_bijection C.generators (fun g ↦ decide (g.1 0 = 0)) with
      ⟨f₀, hf₀_inj, hf₀_get, hf₀_mem⟩
    let l₀ := C.generators.filter (fun g ↦ decide (g.1 0 = 0))
    have hlen₀ : (l₀.map (fun g ↦ Fin.tail g.1)).length = l₀.length := List.length_map _
    have h0 := congrFun heq 0
    simp only [Fin.cons_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show q 0 ≤ 1 by omega) with hq0 | hq1
    · have hsum1 : ∑ i : Fin C.generators.length, a i * C.ray i 0 = 1 := by omega
      have hex : ∃ i₀ : Fin C.generators.length, a i₀ * C.ray i₀ 0 ≠ 0 := by
        by_contra hall; push Not at hall
        have := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hall i; omega
      rcases hex with ⟨i₀, hi₀_ne⟩
      have hterm1 : a i₀ * C.ray i₀ 0 = 1 := by
        have := Finset.single_le_sum (f := fun i ↦ a i * C.ray i 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀); omega
      have ha_i₀ : a i₀ = 1 := Nat.eq_one_of_mul_eq_one_right hterm1
      have hray_i₀ : C.ray i₀ 0 = 1 := Nat.eq_one_of_mul_eq_one_left hterm1
      have hrest0 : ∀ j : Fin C.generators.length, j ≠ i₀ → a j * C.ray j 0 = 0 := fun j hj ↦ by
        have := Finset.add_le_sum (f := fun i ↦ a i * C.ray i 0) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀) (Finset.mem_univ j) hj.symm; omega
      let a' : Fin C.generators.length → ℕ := fun i ↦ if i = i₀ then 0 else a i
      have ha'0 : ∀ i, C.ray i 0 ≠ 0 → a' i = 0 := fun i hi ↦ by
        by_cases h : i = i₀
        · simp [a', h]
        · simp only [a', h, ↓reduceIte]
          exact (Nat.mul_eq_zero.mp (hrest0 i h)).resolve_right hi
      let L : SliceLinearSet k :=
        ⟨Fin.tail q + Fin.tail (C.ray i₀), l₀.map (fun g ↦ Fin.tail g.1)⟩
      refine ⟨L, ?_, ⟨fun j ↦ a' (f₀ (finCongr hlen₀ j)), funext fun r ↦ ?_⟩⟩
      · simp only [HalfOpenCone.sliceAtOne, List.mem_flatMap]
        refine ⟨q, hq, ?_⟩
        simp only [hq0, Nat.zero_ne_one, ↓reduceIte]
        have hgen1 : C.generators[i₀.val].1 0 = 1 := by rw [← HalfOpenCone.ray_def]; exact hray_i₀
        exact List.mem_map.mpr ⟨Fin.tail (C.ray i₀),
          List.mem_map.mpr ⟨C.generators[i₀.val],
            List.mem_filter.mpr ⟨List.getElem_mem i₀.isLt, by simp [hgen1]⟩,
            by rw [HalfOpenCone.ray_def]⟩, rfl⟩
      · have hr := congrFun heq r.succ
        simp only [Fin.cons_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
        simp only [L, SliceLinearSet.eval_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Fin.tail]
        rw [hr, add_assoc]; congr 1
        rw [← sum_freePeriods_eq C a' ha'0 f₀ hf₀_inj hf₀_get hf₀_mem r,
          ← Finset.add_sum_erase _ (fun i ↦ a i * C.ray i r.succ) (Finset.mem_univ i₀),
          ha_i₀, one_mul,
          ← Finset.add_sum_erase _ (fun i ↦ a' i * C.ray i r.succ) (Finset.mem_univ i₀)]
        simp only [a', ↓reduceIte, zero_mul, zero_add]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    · have hsum0 : ∑ i : Fin C.generators.length, a i * C.ray i 0 = 0 := by omega
      have ha0 : ∀ i, C.ray i 0 ≠ 0 → a i = 0 := fun i hi ↦
        (Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i))).resolve_right
          hi
      let L : SliceLinearSet k := ⟨Fin.tail q, l₀.map (fun g ↦ Fin.tail g.1)⟩
      refine ⟨L, List.mem_flatMap.mpr ⟨q, hq, by simp [hq1, L, l₀]⟩,
        ⟨fun j ↦ a (f₀ (finCongr hlen₀ j)), funext fun r ↦ ?_⟩⟩
      have hr := congrFun heq r.succ
      simp only [Fin.cons_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
      simp only [L, SliceLinearSet.eval_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Fin.tail]
      rw [hr, ← sum_freePeriods_eq C a ha0 f₀ hf₀_inj hf₀_get hf₀_mem r]

/-- Computably decompose the integer solution set of homogeneous linear inequalities
`a · (1, y) ≥ 0` on `y ∈ ℕ^k` into pairwise disjoint unambiguous linear sets. -/
def polyhedralSliceDecomp {k : ℕ} (as : List (Fin (k + 1) → ℤ)) : List (SliceLinearSet k) :=
  (HalfOpenCone.polyhedralConeDecomp as).flatMap HalfOpenCone.sliceAtOne

theorem isUnambiguous_polyhedralSliceDecomp {k : ℕ} (as : List (Fin (k + 1) → ℤ)) :
    ∀ L ∈ polyhedralSliceDecomp as, L.IsUnambiguous := fun L hL ↦ by
  rcases List.mem_flatMap.mp hL with ⟨C, hC, hLC⟩
  exact C.isUnambiguous_sliceAtOne (HalfOpenCone.isSimplicial_polyhedralConeDecomp as C hC) L hLC

theorem pairwise_disjoint_polyhedralSliceDecomp {k : ℕ} (as : List (Fin (k + 1) → ℤ)) :
    (polyhedralSliceDecomp as).Pairwise (fun L₁ L₂ ↦ Disjoint L₁.toSet L₂.toSet) := by
  have hsimp := HalfOpenCone.isSimplicial_polyhedralConeDecomp as
  have hdisj := HalfOpenCone.pairwise_disjoint_polyhedralConeDecomp as
  rw [polyhedralSliceDecomp]; generalize HalfOpenCone.polyhedralConeDecomp as = cs at hsimp hdisj ⊢
  induction cs with
  | nil => simp
  | cons C rest ih =>
    rw [List.flatMap_cons, List.pairwise_append]; rw [List.pairwise_cons] at hdisj
    refine ⟨C.pairwise_disjoint_sliceAtOne (hsimp C (by simp)),
      ih (fun C' hC' ↦ hsimp C' (by simp [hC'])) hdisj.2, fun L₁ hL₁ L₂ hL₂ ↦ ?_⟩
    rcases List.mem_flatMap.mp hL₂ with ⟨C₂, hC₂, hL₂C₂⟩
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ Set.disjoint_left.mp (hdisj.1 C₂ hC₂)
      ((Set.ext_iff.mp (C.toSet_sliceAtOne (hsimp C (by simp))) y).mp
        (Set.mem_iUnion₂.mpr ⟨L₁, hL₁, hy₁⟩))
      ((Set.ext_iff.mp (C₂.toSet_sliceAtOne (hsimp C₂ (by simp [hC₂]))) y).mp
        (Set.mem_iUnion₂.mpr ⟨L₂, hL₂C₂, hy₂⟩))

theorem toSet_polyhedralSliceDecomp {k : ℕ} (as : List (Fin (k + 1) → ℤ)) :
    (⋃ L ∈ polyhedralSliceDecomp as, L.toSet) =
      {y : Fin k → ℕ | ∀ a ∈ as, 0 ≤ a 0 + ∑ i : Fin k, a i.succ * (y i : ℤ)} := by
  ext y
  simp only [polyhedralSliceDecomp, Set.mem_iUnion, List.mem_flatMap, exists_prop,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨L, ⟨C, hC, hLC⟩, hy⟩ a ha
    have hmemC : (fun r ↦ (Fin.cons (α := fun _ ↦ ℕ) 1 y r : ℚ)) ∈ C.toSet :=
      (Set.ext_iff.mp (C.toSet_sliceAtOne
        (HalfOpenCone.isSimplicial_polyhedralConeDecomp as C hC)) y).mp
        (Set.mem_iUnion₂.mpr ⟨L, hLC, hy⟩)
    have hq := ((Set.ext_iff.mp (HalfOpenCone.toSet_polyhedralConeDecomp as) _).mp
      (Set.mem_iUnion₂.mpr ⟨C, hC, hmemC⟩)).2 a ha
    rw [Fin.sum_univ_succ] at hq
    simp only [Fin.cons_zero, Nat.cast_one, mul_one, Fin.cons_succ] at hq; exact_mod_cast hq
  · intro hy
    have hmemU : (fun r ↦ (Fin.cons (α := fun _ ↦ ℕ) 1 y r : ℚ)) ∈
        ⋃ C' ∈ HalfOpenCone.polyhedralConeDecomp as, C'.toSet := by
      rw [HalfOpenCone.toSet_polyhedralConeDecomp]
      refine ⟨fun _ ↦ Nat.cast_nonneg _, fun a ha ↦ ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Nat.cast_one, mul_one, Fin.cons_succ]
      exact_mod_cast hy a ha
    rcases Set.mem_iUnion₂.mp hmemU with ⟨C, hC, hmemC⟩
    rcases Set.mem_iUnion₂.mp ((Set.ext_iff.mp (C.toSet_sliceAtOne
      (HalfOpenCone.isSimplicial_polyhedralConeDecomp as C hC)) y).mpr hmemC) with ⟨L, hLC, hyL⟩
    exact ⟨L, ⟨C, hC, hLC⟩, hyL⟩

/-! ### 3. Computable Disjointification of Polyhedral Descriptions -/

private def elemDisjointCompl {k : ℕ} : ElementaryConstraint k → Desc k
  | .eq u a => [[.gt u a], [.gt (-u) (-a)]]
  | .gt u a => [[.gt (-u) (-(a + 1))]]
  | .modEq u a b =>
    ((List.range b.val).filter (fun r : ℕ ↦ !decide ((r : ℤ) ≡ a [ZMOD (b : ℤ)]))).map
      fun r : ℕ ↦ [.modEq u (r : ℤ) b]

private theorem pairwise_disjoint_elemDisjointCompl {k : ℕ} (c : ElementaryConstraint k) :
    (elemDisjointCompl c).Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) := by
  cases c with
  | eq u a =>
    rw [elemDisjointCompl, List.pairwise_pair, Set.disjoint_left]; intro z h1 h2
    simp only [mem_basicToSet, List.mem_singleton, forall_eq, ElementaryConstraint.mem_toSet_gt,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h1 h2; omega
  | gt u a => simp [elemDisjointCompl]
  | modEq u a b =>
    rw [elemDisjointCompl, List.pairwise_map]
    refine (List.nodup_range.filter _).imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne ↦ ?_
    rw [List.mem_filter, List.mem_range] at hr₁ hr₂
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    simp only [mem_basicToSet, List.mem_singleton, forall_eq,
      ElementaryConstraint.mem_toSet_modEq] at hz₁ hz₂
    have hmod : (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (b : ℤ)] := hz₁.symm.trans hz₂
    have h1 := Int.emod_eq_of_lt (Nat.cast_nonneg r₁)
      (show (r₁ : ℤ) < (b : ℤ) by exact_mod_cast hr₁.1)
    have h2 := Int.emod_eq_of_lt (Nat.cast_nonneg r₂)
      (show (r₂ : ℤ) < (b : ℤ) by exact_mod_cast hr₂.1)
    rw [Int.ModEq, h1, h2] at hmod; exact hne (by exact_mod_cast hmod)

private theorem toSet_elemDisjointCompl {k : ℕ} (c : ElementaryConstraint k) :
    (elemDisjointCompl c).toSet = c.toSetᶜ := by
  ext z
  cases c with
  | eq u a =>
    simp only [elemDisjointCompl, Desc.mem_toSet, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_compl_iff, ElementaryConstraint.mem_toSet_eq]
    constructor
    · rintro ⟨bs, rfl | rfl, hbs⟩
      · have h := hbs (.gt u a) (by simp); rw [ElementaryConstraint.mem_toSet_gt] at h; omega
      · have h := hbs (.gt (-u) (-a)) (by simp); rw [ElementaryConstraint.mem_toSet_gt] at h
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h; omega
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨[.gt (-u) (-a)], Or.inr rfl, fun c hc ↦ ?_⟩
        simp only [List.mem_singleton] at hc; subst hc; rw [ElementaryConstraint.mem_toSet_gt]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; omega
      · refine ⟨[.gt u a], Or.inl rfl, fun c hc ↦ ?_⟩
        simp only [List.mem_singleton] at hc; subst hc
        rw [ElementaryConstraint.mem_toSet_gt]; omega
  | gt u a =>
    simp only [elemDisjointCompl, Desc.mem_toSet, List.mem_singleton, exists_eq_left,
      forall_eq, ElementaryConstraint.mem_toSet_gt, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, Set.mem_compl_iff]; omega
  | modEq u a b =>
    simp only [elemDisjointCompl, Desc.mem_toSet, List.mem_map, List.mem_filter,
      Bool.not_eq_true', decide_eq_false_iff_not, Set.mem_compl_iff,
      ElementaryConstraint.mem_toSet_modEq]
    constructor
    · rintro ⟨_, ⟨r, ⟨_, hne⟩, rfl⟩, hbs⟩ hmod
      have h := hbs (.modEq u (r : ℤ) b) (by simp)
      rw [ElementaryConstraint.mem_toSet_modEq] at h; exact hne (h.symm.trans hmod)
    · intro hnot
      let s := ∑ i, u i * z i
      have hbpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b.pos
      have hnn : 0 ≤ s % (b : ℤ) := Int.emod_nonneg s (ne_of_gt hbpos)
      let r : ℕ := (s % (b : ℤ)).toNat
      have hr_cast : (r : ℤ) = s % (b : ℤ) := Int.toNat_of_nonneg hnn
      have hr_lt : r < b.val := by exact_mod_cast (hr_cast ▸ Int.emod_lt_of_pos s hbpos)
      have hs_mod : s ≡ (r : ℤ) [ZMOD (b : ℤ)] := by rw [Int.ModEq, hr_cast, Int.emod_emod]
      refine ⟨[.modEq u (r : ℤ) b],
        ⟨r, ⟨List.mem_range.mpr hr_lt, fun hra ↦ hnot (hs_mod.trans hra)⟩, rfl⟩, fun c hc ↦ ?_⟩
      simp only [List.mem_singleton] at hc; subst hc
      rw [ElementaryConstraint.mem_toSet_modEq]; exact hs_mod

private def basicDisjointCompl {k : ℕ} : BasicDesc k → Desc k
  | [] => []
  | c :: rest => elemDisjointCompl c ++ (basicDisjointCompl rest).map (c :: ·)

private theorem pairwise_disjoint_basicDisjointCompl {k : ℕ} (bs : BasicDesc k) :
    (basicDisjointCompl bs).Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) := by
  induction bs with
  | nil => simp [basicDisjointCompl]
  | cons c rest ih =>
    simp only [basicDisjointCompl, List.pairwise_append, List.pairwise_map]
    refine ⟨pairwise_disjoint_elemDisjointCompl c,
      ih.imp fun h ↦ Disjoint.mono (by rw [basicToSet_cons]; exact Set.inter_subset_right)
        (by rw [basicToSet_cons]; exact Set.inter_subset_right) h, fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    rcases List.mem_map.mp hb₂ with ⟨b₂', _, rfl⟩
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    have hcompl : z ∈ c.toSetᶜ := by
      rw [← toSet_elemDisjointCompl c]
      exact Desc.mem_toSet.mpr ⟨b₁, hb₁, fun c' hc' ↦ mem_basicToSet.mp hz₁ c' hc'⟩
    rw [basicToSet_cons] at hz₂; exact hcompl hz₂.1

private theorem toSet_basicDisjointCompl {k : ℕ} (bs : BasicDesc k) :
    (basicDisjointCompl bs).toSet = (basicToSet bs)ᶜ := by
  induction bs with
  | nil => simp [basicDisjointCompl, Desc.toSet_nil, basicToSet_nil]
  | cons c rest ih =>
    ext z
    simp only [basicDisjointCompl, Desc.toSet_append, Set.mem_union, toSet_elemDisjointCompl,
      Set.mem_compl_iff, basicToSet_cons, Set.mem_inter_iff, not_and_or]
    constructor
    · rintro (hc | hrest)
      · exact Or.inl hc
      · rcases Desc.mem_toSet.mp hrest with ⟨_, hbs', hz⟩
        rcases List.mem_map.mp hbs' with ⟨b', hb', rfl⟩
        refine Or.inr (show z ∈ (basicToSet rest)ᶜ from ?_)
        rw [← ih]; exact Desc.mem_toSet.mpr ⟨b', hb', fun c' hc' ↦ hz c' (by simp [hc'])⟩
    · rintro (hc | hrest)
      · exact Or.inl hc
      · by_cases hzc : z ∈ c.toSet
        · right
          rcases Desc.mem_toSet.mp (by rw [ih]; exact hrest) with ⟨b', hb', hz⟩
          exact Desc.mem_toSet.mpr ⟨c :: b', List.mem_map.mpr ⟨b', hb', rfl⟩, fun c' hc' ↦ by
            rcases List.mem_cons.mp hc' with rfl | hc' <;> [exact hzc; exact hz c' hc']⟩
        · exact Or.inl hzc

private def disjointInter {k : ℕ} (d₁ d₂ : Desc k) : Desc k :=
  d₁.flatMap fun b₁ ↦ d₂.map (b₁ ++ ·)

private theorem pairwise_disjoint_disjointInter {k : ℕ} {d₁ d₂ : Desc k}
    (h₁ : d₁.Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)))
    (h₂ : d₂.Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂))) :
    (disjointInter d₁ d₂).Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) := by
  induction d₁ with
  | nil => simp [disjointInter]
  | cons b₁ rest ih =>
    rw [List.pairwise_cons] at h₁
    simp only [disjointInter] at ih ⊢; rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (h₂.imp fun h ↦ Disjoint.mono
      (by rw [basicToSet_append]; exact Set.inter_subset_right)
      (by rw [basicToSet_append]; exact Set.inter_subset_right) h), ih h₁.2, fun x hx y hy ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hy with ⟨b₂, hb₂, hy₂⟩
    rcases List.mem_map.mp hy₂ with ⟨_, _, rfl⟩
    exact Disjoint.mono (by rw [basicToSet_append]; exact Set.inter_subset_left)
      (by rw [basicToSet_append]; exact Set.inter_subset_left) (h₁.1 b₂ hb₂)

private theorem toSet_disjointInter {k : ℕ} (d₁ d₂ : Desc k) :
    (disjointInter d₁ d₂).toSet = d₁.toSet ∩ d₂.toSet := by
  ext z
  simp only [disjointInter, Desc.mem_toSet, List.mem_flatMap, List.mem_map, Set.mem_inter_iff]
  exact ⟨fun ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, hz⟩ ↦
      ⟨⟨b₁, hb₁, fun c hc ↦ hz c (List.mem_append_left _ hc)⟩,
        ⟨b₂, hb₂, fun c hc ↦ hz c (List.mem_append_right _ hc)⟩⟩,
    fun ⟨⟨b₁, hb₁, hz₁⟩, ⟨b₂, hb₂, hz₂⟩⟩ ↦ ⟨b₁ ++ b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, fun c hc ↦ by
      rcases List.mem_append.mp hc with h | h <;> [exact hz₁ c h; exact hz₂ c h]⟩⟩

private def subtractAcc {k : ℕ} (b : BasicDesc k) (acc : Desc k) : Desc k :=
  acc.foldl (fun cur prev ↦ disjointInter cur (basicDisjointCompl prev)) [b]

private theorem subtractAcc_spec {k : ℕ} (b : BasicDesc k) (acc : Desc k) :
    (subtractAcc b acc).Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) ∧
    (subtractAcc b acc).toSet = basicToSet b \ acc.toSet := by
  have hgen : ∀ (cur l : Desc k),
      cur.Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) →
      (l.foldl (fun c prev ↦ disjointInter c (basicDisjointCompl prev)) cur).Pairwise
        (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) ∧
      Desc.toSet (l.foldl (fun c prev ↦ disjointInter c (basicDisjointCompl prev)) cur) =
        cur.toSet \ l.toSet := by
    intro cur l
    induction l generalizing cur with
    | nil => intro hcur; simp [Desc.toSet_nil, hcur]
    | cons prev rest ih =>
      intro hcur; simp only [List.foldl_cons]
      rcases ih _ (pairwise_disjoint_disjointInter hcur
        (pairwise_disjoint_basicDisjointCompl prev)) with ⟨hpw, hset⟩
      refine ⟨hpw, ?_⟩
      rw [hset, toSet_disjointInter, toSet_basicDisjointCompl, Desc.toSet_cons]
      ext z; simp [Set.mem_sdiff, not_or, and_assoc]
  rcases hgen [b] acc (List.pairwise_singleton _ _) with ⟨hpw, hset⟩
  refine ⟨hpw, ?_⟩
  have hsing : Desc.toSet [b] = basicToSet b := by
    rw [Desc.toSet_cons, Desc.toSet_nil, Set.union_empty]
  rw [subtractAcc, hset, hsing]

private def disjointifyAux {k : ℕ} (acc : Desc k) : Desc k → Desc k
  | [] => []
  | b :: rest => subtractAcc b acc ++ disjointifyAux (b :: acc) rest

private theorem disjointifyAux_spec {k : ℕ} (acc ds : Desc k) :
    (disjointifyAux acc ds).Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) ∧
    (disjointifyAux acc ds).toSet = ds.toSet \ acc.toSet := by
  induction ds generalizing acc with
  | nil => simp [disjointifyAux, Desc.toSet_nil]
  | cons b rest ih =>
    simp only [disjointifyAux]
    rcases subtractAcc_spec b acc with ⟨hpw1, hset1⟩
    rcases ih (b :: acc) with ⟨hpw2, hset2⟩
    refine ⟨List.pairwise_append.mpr
      ⟨hpw1, hpw2, fun x hx y hy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩, ?_⟩
    · have h1 : z ∈ (subtractAcc b acc).toSet :=
        Desc.mem_toSet.mpr ⟨x, hx, fun c hc ↦ mem_basicToSet.mp hzx c hc⟩
      have h2 : z ∈ (disjointifyAux (b :: acc) rest).toSet :=
        Desc.mem_toSet.mpr ⟨y, hy, fun c hc ↦ mem_basicToSet.mp hzy c hc⟩
      rw [hset1] at h1; rw [hset2, Desc.toSet_cons] at h2; exact h2.2 (Or.inl h1.1)
    · rw [Desc.toSet_append, hset1, hset2, Desc.toSet_cons, Desc.toSet_cons]
      ext z; simp only [Set.mem_union, Set.mem_sdiff, not_or]; tauto

/-- Computably convert any polyhedral description into an equivalent list of pairwise disjoint
basic descriptions. -/
def Desc.disjointify {k : ℕ} (d : Desc k) : Desc k :=
  disjointifyAux [] d

theorem Desc.pairwise_disjoint_disjointify {k : ℕ} (d : Desc k) :
    d.disjointify.Pairwise (fun b₁ b₂ ↦ Disjoint (basicToSet b₁) (basicToSet b₂)) :=
  (disjointifyAux_spec [] d).1

theorem Desc.toSet_disjointify {k : ℕ} (d : Desc k) :
    d.disjointify.toSet = d.toSet := by
  have h := (disjointifyAux_spec [] d).2
  simpa [Desc.disjointify, Desc.toSet_nil] using h

/-! ### 4. Congruence Elimination and Linear-Set Decomposition on `ℕ^k` -/

private def lcmModuli {k : ℕ} : BasicDesc k → ℕ+
  | [] => 1
  | .modEq _ _ b :: rest =>
    ⟨Nat.lcm b.val (lcmModuli rest).val,
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero b.ne_zero (lcmModuli rest).ne_zero)⟩
  | _ :: rest => lcmModuli rest

private theorem dvd_lcmModuli {k : ℕ} {bs : BasicDesc k} {u : Fin k → ℤ} {a : ℤ} {b : ℕ+}
    (h : ElementaryConstraint.modEq u a b ∈ bs) : (b : ℕ) ∣ (lcmModuli bs : ℕ) := by
  induction bs with
  | nil => simp at h
  | cons c rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.dvd_lcm_left b.val (lcmModuli rest).val
    · cases c with
      | eq _ _ => exact ih hrest
      | gt _ _ => exact ih hrest
      | modEq _ _ b' => exact dvd_trans (ih hrest) (Nat.dvd_lcm_right b'.val _)

private def checkModEqs {k : ℕ} (bs : BasicDesc k) (r : Fin k → ℕ) : Bool :=
  bs.all fun c ↦
    match c with
    | .modEq u a b => decide ((∑ i, u i * (r i : ℤ)) ≡ a [ZMOD (b : ℤ)])
    | _ => true

private def basicToHomogIneqs {k : ℕ} (M : ℕ+) (r : Fin k → ℕ) :
    BasicDesc k → List (Fin (k + 1) → ℤ)
  | [] => []
  | .gt u a :: rest =>
    Fin.cons (α := fun _ ↦ ℤ) (∑ i, u i * (r i : ℤ) - a - 1) (fun i ↦ (M : ℤ) * u i) ::
      basicToHomogIneqs M r rest
  | .eq u a :: rest =>
    Fin.cons (α := fun _ ↦ ℤ) (∑ i, u i * (r i : ℤ) - a) (fun i ↦ (M : ℤ) * u i) ::
    Fin.cons (α := fun _ ↦ ℤ) (a - ∑ i, u i * (r i : ℤ)) (fun i ↦ -(M : ℤ) * u i) ::
      basicToHomogIneqs M r rest
  | .modEq _ _ _ :: rest => basicToHomogIneqs M r rest

private theorem mem_basicToSet_residue_iff {k : ℕ} (bs : BasicDesc k) (r y : Fin k → ℕ) :
    let M := lcmModuli bs
    (fun i ↦ ((r i + M.val * y i : ℕ) : ℤ)) ∈ basicToSet bs ↔
      checkModEqs bs r = true ∧
      ∀ a ∈ basicToHomogIneqs M r bs, 0 ≤ a 0 + ∑ i : Fin k, a i.succ * (y i : ℤ) := by
  intro M
  have hsum_sub : ∀ u : Fin k → ℤ,
      ∑ i, u i * ((r i + M.val * y i : ℕ) : ℤ) =
        (∑ i, u i * (r i : ℤ)) + ∑ i, ((M : ℤ) * u i) * (y i : ℤ) := fun u ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hmod_inv : ∀ u a b, ElementaryConstraint.modEq u a b ∈ bs →
      ((∑ i, u i * ((r i + M.val * y i : ℕ) : ℤ)) ≡ a [ZMOD (b : ℤ)] ↔
        (∑ i, u i * (r i : ℤ)) ≡ a [ZMOD (b : ℤ)]) := fun u a b hmem ↦ by
    rw [hsum_sub]
    have hdvd : (b : ℤ) ∣ (M : ℤ) := by exact_mod_cast dvd_lcmModuli hmem
    have hzero : (∑ i, ((M : ℤ) * u i) * (y i : ℤ)) ≡ 0 [ZMOD (b : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hshift : (∑ i, u i * (r i : ℤ)) + ∑ i, ((M : ℤ) * u i) * (y i : ℤ) ≡
        (∑ i, u i * (r i : ℤ)) [ZMOD (b : ℤ)] := by
      simpa using (Int.ModEq.refl (∑ i, u i * (r i : ℤ))).add hzero
    exact ⟨fun h ↦ hshift.symm.trans h, fun h ↦ hshift.trans h⟩
  have hgen : ∀ (l : BasicDesc k), (∀ u a b, .modEq u a b ∈ l → .modEq u a b ∈ bs) →
      ((∀ c ∈ l, (fun i ↦ ((r i + M.val * y i : ℕ) : ℤ)) ∈ c.toSet) ↔
        checkModEqs l r = true ∧
        ∀ a ∈ basicToHomogIneqs M r l, 0 ≤ a 0 + ∑ i : Fin k, a i.succ * (y i : ℤ)) := by
    intro l hl
    induction l with
    | nil => simp [checkModEqs, basicToHomogIneqs]
    | cons c rest ih =>
      have ih' := ih fun u a b h ↦ hl u a b (by simp [h])
      cases c with
      | gt u a =>
        simp only [List.mem_cons, forall_eq_or_imp, ElementaryConstraint.mem_toSet_gt, hsum_sub,
          checkModEqs, List.all_cons, Bool.true_and, basicToHomogIneqs, Fin.cons_zero,
          Fin.cons_succ] at ih' ⊢
        rw [ih']
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, by omega, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨by omega, h2, h3⟩⟩
      | eq u a =>
        simp only [List.mem_cons, forall_eq_or_imp, ElementaryConstraint.mem_toSet_eq, hsum_sub,
          checkModEqs, List.all_cons, Bool.true_and, basicToHomogIneqs, Fin.cons_zero,
          Fin.cons_succ] at ih' ⊢
        rw [ih']
        have hneg : ∑ i, (-(M : ℤ) * u i) * (y i : ℤ) = -(∑ i, ((M : ℤ) * u i) * (y i : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hneg]
        exact ⟨fun ⟨heq, hchk, hrest⟩ ↦ ⟨hchk, by omega, by omega, hrest⟩,
          fun ⟨hchk, hge, hle, hrest⟩ ↦ ⟨by omega, hchk, hrest⟩⟩
      | modEq u a b =>
        simp only [List.mem_cons, forall_eq_or_imp, ElementaryConstraint.mem_toSet_modEq,
          checkModEqs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, basicToHomogIneqs]
          at ih' ⊢
        rw [hmod_inv u a b (hl u a b (by simp)), ih']; tauto
  rw [mem_basicToSet]; exact hgen bs fun _ _ _ h ↦ h

private def SliceLinearSet.affineLift {k : ℕ} (r : Fin k → ℕ) (M : ℕ+) (L : SliceLinearSet k) :
    SliceLinearSet k :=
  ⟨r + M.val • L.base, L.periods.map (fun p ↦ M.val • p)⟩

private theorem SliceLinearSet.isUnambiguous_affineLift {k : ℕ} (r : Fin k → ℕ) (M : ℕ+)
    {L : SliceLinearSet k} (hL : L.IsUnambiguous) : (L.affineLift r M).IsUnambiguous := by
  rw [SliceLinearSet.isUnambiguous_def, Fintype.linearIndependent_iff] at hL ⊢
  intro g hg i
  have hlen : (L.affineLift r M).periods.length = L.periods.length := List.length_map _
  have hM : (M.val : ℚ) ≠ 0 := by exact_mod_cast M.ne_zero
  let g' : Fin L.periods.length → ℚ := fun j ↦ g (finCongr hlen.symm j)
  have hg' : ∑ j, g' j • (fun r' ↦ (L.periods[j.val] r' : ℚ)) = 0 := funext fun r' ↦ by
    have hr' := congrFun hg r'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr' ⊢
    have hscaled : (M.val : ℚ) * ∑ j : Fin L.periods.length, g' j * (L.periods[j.val] r' : ℚ) =
        0 := by
      rw [Finset.mul_sum, ← hr']
      refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
      have hget : (L.affineLift r M).periods[(finCongr hlen.symm j).val] =
          M.val • L.periods[j.val] := by
        simp only [SliceLinearSet.affineLift, List.getElem_map]; rfl
      rw [hget]; simp only [g', Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; ring
    exact (mul_eq_zero.mp hscaled).resolve_left hM
  exact (congrArg g (Fin.ext rfl)).symm.trans (hL g' hg' (finCongr hlen i))

private theorem SliceLinearSet.toSet_affineLift {k : ℕ} (r : Fin k → ℕ) (M : ℕ+)
    (L : SliceLinearSet k) :
    (L.affineLift r M).toSet = (fun y ↦ r + M.val • y) '' L.toSet := by
  have hlen : (L.affineLift r M).periods.length = L.periods.length := List.length_map _
  ext x; simp only [SliceLinearSet.mem_toSet, Set.mem_image]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨L.eval (fun j ↦ c (finCongr hlen.symm j)), ⟨_, rfl⟩, funext fun i ↦ ?_⟩
    simp only [SliceLinearSet.eval_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, mul_add, Finset.mul_sum]
    rw [← add_assoc]; congr 1
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
    have hget : (L.affineLift r M).periods[(finCongr hlen.symm j).val] =
        M.val • L.periods[j.val] := by simp only [SliceLinearSet.affineLift, List.getElem_map]; rfl
    rw [hget]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun j ↦ c (finCongr hlen j), funext fun i ↦ ?_⟩
    simp only [SliceLinearSet.eval_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, mul_add, Finset.mul_sum]
    rw [← add_assoc]; congr 1
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
    have hget : (L.affineLift r M).periods[j.val] =
        M.val • L.periods[(finCongr hlen j).val] := by
      simp only [SliceLinearSet.affineLift, List.getElem_map]; rfl
    rw [hget]; simp only [Pi.smul_apply, smul_eq_mul]; ring

private def basicLinearSets {k : ℕ} (bs : BasicDesc k) : List (SliceLinearSet k) :=
  let M := lcmModuli bs
  (boxPoints (fun _ : Fin k ↦ M.val - 1)).flatMap fun r ↦
    if checkModEqs bs r then
      (polyhedralSliceDecomp (basicToHomogIneqs M r bs)).map (SliceLinearSet.affineLift r M)
    else []

private theorem isUnambiguous_basicLinearSets {k : ℕ} (bs : BasicDesc k) :
    ∀ L ∈ basicLinearSets bs, L.IsUnambiguous := fun L hL ↦ by
  rcases List.mem_flatMap.mp hL with ⟨r, _, hrL⟩
  split_ifs at hrL
  · rcases List.mem_map.mp hrL with ⟨L', hL', rfl⟩
    exact L'.isUnambiguous_affineLift r (lcmModuli bs)
      (isUnambiguous_polyhedralSliceDecomp _ L' hL')
  · simp at hrL

private theorem pairwise_disjoint_basicLinearSets {k : ℕ} (bs : BasicDesc k) :
    (basicLinearSets bs).Pairwise (fun L₁ L₂ ↦ Disjoint L₁.toSet L₂.toSet) := by
  have hMpos : 0 < (lcmModuli bs).val := (lcmModuli bs).pos
  have hinj : ∀ r : Fin k → ℕ,
      Function.Injective (fun y : Fin k → ℕ ↦ r + (lcmModuli bs).val • y) :=
    fun r y₁ y₂ heq ↦ funext fun i ↦ by
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      exact Nat.eq_of_mul_eq_mul_left hMpos (by omega)
  refine pairwise_flatMap_disjoint (nodup_boxPoints (fun _ : Fin k ↦ (lcmModuli bs).val - 1)) ?_ ?_
  · intro r _
    split_ifs
    · rw [List.pairwise_map]
      refine (pairwise_disjoint_polyhedralSliceDecomp _).imp fun h ↦ ?_
      rw [SliceLinearSet.toSet_affineLift, SliceLinearSet.toSet_affineLift]
      exact Set.disjoint_image_of_injective (hinj r) h
    · exact List.Pairwise.nil
  · intro r₁ hr₁ r₂ hr₂ hne L₁ hL₁ L₂ hL₂
    rw [mem_boxPoints] at hr₁ hr₂
    split_ifs at hL₁ hL₂
    · rcases List.mem_map.mp hL₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hL₂ with ⟨_, _, rfl⟩
      rw [SliceLinearSet.toSet_affineLift, SliceLinearSet.toSet_affineLift, Set.disjoint_left]
      rintro _ ⟨y₁, _, rfl⟩ ⟨y₂, _, heq⟩
      apply hne; funext i
      have hi := congrFun heq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have h1 : (r₁ i + (lcmModuli bs).val * y₁ i) % (lcmModuli bs).val = r₁ i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hr₁ i; omega)]
      have h2 : (r₂ i + (lcmModuli bs).val * y₂ i) % (lcmModuli bs).val = r₂ i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hr₂ i; omega)]
      rw [← h1, ← h2, hi]
    all_goals simp at hL₁ hL₂

private theorem toSet_basicLinearSets {k : ℕ} (bs : BasicDesc k) :
    (⋃ L ∈ basicLinearSets bs, L.toSet) =
      {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ basicToSet bs} := by
  have hMpos : 0 < (lcmModuli bs).val := (lcmModuli bs).pos
  ext x
  simp only [basicLinearSets, Set.mem_iUnion, List.mem_flatMap, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨L, ⟨r, _, hrL⟩, hxL⟩
    split_ifs at hrL with hchk
    · rcases List.mem_map.mp hrL with ⟨L', hL', rfl⟩
      rw [SliceLinearSet.toSet_affineLift] at hxL
      rcases hxL with ⟨y, hyL', rfl⟩
      have hy_ineq : ∀ a ∈ basicToHomogIneqs (lcmModuli bs) r bs,
          0 ≤ a 0 + ∑ i : Fin k, a i.succ * (y i : ℤ) := by
        have hm : y ∈ ⋃ L'' ∈ polyhedralSliceDecomp (basicToHomogIneqs (lcmModuli bs) r bs),
            L''.toSet := Set.mem_iUnion₂.mpr ⟨L', hL', hyL'⟩
        rw [toSet_polyhedralSliceDecomp] at hm; exact hm
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (mem_basicToSet_residue_iff bs r y).mpr ⟨hchk, hy_ineq⟩
    · simp at hrL
  · intro hx
    let r : Fin k → ℕ := fun i ↦ x i % (lcmModuli bs).val
    let y : Fin k → ℕ := fun i ↦ x i / (lcmModuli bs).val
    have hxy : ∀ i, r i + (lcmModuli bs).val * y i = x i := fun i ↦ by
      simp only [r, y]; linarith [Nat.div_add_mod (x i) (lcmModuli bs).val]
    have hx' : (fun i ↦ ((r i + (lcmModuli bs).val * y i : ℕ) : ℤ)) ∈ basicToSet bs := by
      simpa [hxy] using hx
    rcases (mem_basicToSet_residue_iff bs r y).mp hx' with ⟨hchk, hy_ineq⟩
    have hyU : y ∈ ⋃ L' ∈ polyhedralSliceDecomp (basicToHomogIneqs (lcmModuli bs) r bs),
        L'.toSet := by rw [toSet_polyhedralSliceDecomp]; exact hy_ineq
    rcases Set.mem_iUnion₂.mp hyU with ⟨L', hL', hyL'⟩
    refine ⟨L'.affineLift r (lcmModuli bs), ⟨r, (mem_boxPoints _ r).mpr (fun i ↦ ?_), ?_⟩, ?_⟩
    · have := Nat.mod_lt (x i) hMpos; dsimp only [r]; omega
    · simp only [hchk, ↓reduceIte]; exact List.mem_map.mpr ⟨L', hL', rfl⟩
    · rw [SliceLinearSet.toSet_affineLift]
      exact ⟨y, hyL', funext fun i ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hxy i⟩

/-- Computably decompose `{x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ d.toSet}` into pairwise disjoint
unambiguous linear sets. -/
def Desc.toLinearSets {k : ℕ} (d : Desc k) : List (SliceLinearSet k) :=
  d.disjointify.flatMap basicLinearSets

theorem Desc.isUnambiguous_toLinearSets {k : ℕ} (d : Desc k) :
    ∀ L ∈ d.toLinearSets, L.IsUnambiguous := fun L hL ↦ by
  rcases List.mem_flatMap.mp hL with ⟨bs, _, hLbs⟩
  exact isUnambiguous_basicLinearSets bs L hLbs

theorem Desc.pairwise_disjoint_toLinearSets {k : ℕ} (d : Desc k) :
    d.toLinearSets.Pairwise (fun L₁ L₂ ↦ Disjoint L₁.toSet L₂.toSet) := by
  have hdisj := d.pairwise_disjoint_disjointify
  rw [Desc.toLinearSets]; generalize d.disjointify = ds at hdisj ⊢
  induction ds with
  | nil => simp
  | cons bs rest ih =>
    rw [List.flatMap_cons, List.pairwise_append]; rw [List.pairwise_cons] at hdisj
    refine ⟨pairwise_disjoint_basicLinearSets bs, ih hdisj.2, fun L₁ hL₁ L₂ hL₂ ↦ ?_⟩
    rcases List.mem_flatMap.mp hL₂ with ⟨bs₂, hbs₂, hL₂bs₂⟩
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 : (fun i ↦ (x i : ℤ)) ∈ basicToSet bs := by
      have hm : x ∈ ⋃ L ∈ basicLinearSets bs, L.toSet := Set.mem_iUnion₂.mpr ⟨L₁, hL₁, hx₁⟩
      rw [toSet_basicLinearSets] at hm; exact hm
    have h2 : (fun i ↦ (x i : ℤ)) ∈ basicToSet bs₂ := by
      have hm : x ∈ ⋃ L ∈ basicLinearSets bs₂, L.toSet := Set.mem_iUnion₂.mpr ⟨L₂, hL₂bs₂, hx₂⟩
      rw [toSet_basicLinearSets] at hm; exact hm
    exact Set.disjoint_left.mp (hdisj.1 bs₂ hbs₂) h1 h2

theorem Desc.toSet_toLinearSets {k : ℕ} (d : Desc k) :
    (⋃ L ∈ d.toLinearSets, L.toSet) = {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ d.toSet} := by
  ext x
  simp only [Desc.toLinearSets, Set.mem_iUnion, List.mem_flatMap, exists_prop, Set.mem_ofPred_eq]
  rw [← d.toSet_disjointify, Desc.mem_toSet]
  constructor
  · rintro ⟨L, ⟨bs, hbs, hLbs⟩, hxL⟩
    have hm : x ∈ ⋃ L' ∈ basicLinearSets bs, L'.toSet := Set.mem_iUnion₂.mpr ⟨L, hLbs, hxL⟩
    rw [toSet_basicLinearSets] at hm
    exact ⟨bs, hbs, fun c hc ↦ mem_basicToSet.mp hm c hc⟩
  · rintro ⟨bs, hbs, hx⟩
    have hm : x ∈ ⋃ L ∈ basicLinearSets bs, L.toSet := by
      rw [toSet_basicLinearSets]; exact mem_basicToSet.mpr hx
    rcases Set.mem_iUnion₂.mp hm with ⟨L, hLbs, hxL⟩
    exact ⟨L, ⟨bs, hbs, hLbs⟩, hxL⟩

/-! ### 5. Weighted Spherical and Weighted Ball Series -/

/-- Weighted spherical generating series of `X ∩ ℕ^k` with positive weights `w` and offset `B`. -/
noncomputable def weightedSphereSeries {k : ℕ} (X : Set (Fin k → ℤ)) (w : Fin k → ℕ+) (B : ℕ) :
    PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    (Set.ncard {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ X ∧ B + ∑ i, x i * (w i : ℕ) = n} : ℤ)

theorem weightedSphereSeries_def {k : ℕ} (X : Set (Fin k → ℤ)) (w : Fin k → ℕ+) (B : ℕ) :
    weightedSphereSeries X w B =
      PowerSeries.mk fun n ↦
        (Set.ncard {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ X ∧ B + ∑ i, x i * (w i : ℕ) = n} :
          ℤ) := by rfl

/-- Weighted ball (cumulative) generating series of `X ∩ ℕ^k` with positive weights `w` and
offset `B`. -/
noncomputable def weightedBallSeries {k : ℕ} (X : Set (Fin k → ℤ)) (w : Fin k → ℕ+) (B : ℕ) :
    PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    (Set.ncard {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ X ∧ B + ∑ i, x i * (w i : ℕ) ≤ n} : ℤ)

theorem weightedBallSeries_def {k : ℕ} (X : Set (Fin k → ℤ)) (w : Fin k → ℕ+) (B : ℕ) :
    weightedBallSeries X w B =
      PowerSeries.mk fun n ↦
        (Set.ncard {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ X ∧ B + ∑ i, x i * (w i : ℕ) ≤ n} :
          ℤ) := by rfl

/-- The `ℕ`-rational expression for the weighted spherical series of a single linear set. -/
def SliceLinearSet.weightedNRational {k : ℕ} (L : SliceLinearSet k) (w : Fin k → ℕ+) (B : ℕ) :
    NRationalExpr :=
  NRationalExpr.linearSetExpr (B + ∑ i, L.base i * (w i : ℕ))
    (L.periods.map fun p ↦ ∑ i, p i * (w i : ℕ))

private theorem period_weight_pos {k : ℕ} {L : SliceLinearSet k} (hL : L.IsUnambiguous)
    (w : Fin k → ℕ+) {s : ℕ} (hs : s ∈ L.periods.map fun p ↦ ∑ i, p i * (w i : ℕ)) : 1 ≤ s := by
  rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
  have hex : ∃ i : Fin k, p i ≠ 0 := by
    by_contra hall; push Not at hall; exact hL.period_ne_zero hp (funext hall)
  rcases hex with ⟨i, hi⟩
  exact le_trans (Nat.mul_pos (Nat.pos_of_ne_zero hi) (w i).pos)
    (Finset.single_le_sum (f := fun j ↦ p j * (w j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i))

theorem SliceLinearSet.wellFormed_weightedNRational {k : ℕ} {L : SliceLinearSet k}
    (hL : L.IsUnambiguous) (w : Fin k → ℕ+) (B : ℕ) :
    (L.weightedNRational w B).WellFormed :=
  NRationalExpr.wellFormed_linearSetExpr _ fun _ hs ↦ period_weight_pos hL w hs

private theorem finite_weighted_le {k : ℕ} (S : Set (Fin k → ℕ)) (w : Fin k → ℕ+) (B n : ℕ) :
    ({x : Fin k → ℕ | x ∈ S ∧ B + ∑ i, x i * (w i : ℕ) ≤ n}).Finite := by
  refine ((boxPoints (fun _ : Fin k ↦ n)).toFinset.finite_toSet).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Finset.mem_coe, List.mem_toFinset, mem_boxPoints]; intro i
  have hle : x i ≤ x i * (w i : ℕ) := Nat.le_mul_of_pos_right (x i) (w i).pos
  have hsum : x i * (w i : ℕ) ≤ ∑ j, x j * (w j : ℕ) :=
    Finset.single_le_sum (f := fun j ↦ x j * (w j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  omega

private theorem finite_weighted_eq {k : ℕ} (S : Set (Fin k → ℕ)) (w : Fin k → ℕ+) (B n : ℕ) :
    ({x : Fin k → ℕ | x ∈ S ∧ B + ∑ i, x i * (w i : ℕ) = n}).Finite :=
  (finite_weighted_le S w B n).subset fun _ hx ↦ ⟨hx.1, le_of_eq hx.2⟩

theorem SliceLinearSet.eval_weightedNRational {k : ℕ} {L : SliceLinearSet k}
    (hL : L.IsUnambiguous) (w : Fin k → ℕ+) (B : ℕ) :
    (L.weightedNRational w B).eval =
      PowerSeries.mk fun n ↦
        (Set.ncard {x : Fin k → ℕ | x ∈ L.toSet ∧ B + ∑ i, x i * (w i : ℕ) = n} : ℤ) := by
  let ws := L.periods.map fun p ↦ ∑ i, p i * (w i : ℕ)
  have hws : ∀ s ∈ ws, 1 ≤ s := fun _ hs ↦ period_weight_pos hL w hs
  rw [SliceLinearSet.weightedNRational, NRationalExpr.eval_linearSetExpr_eq_mk_card _ ws hws]
  ext n; simp only [PowerSeries.coeff_mk]; congr 1
  have hlen : ws.length = L.periods.length := List.length_map _
  have hweight : ∀ c : Fin ws.length → ℕ,
      B + ∑ i, L.eval (fun j ↦ c (finCongr hlen.symm j)) i * (w i : ℕ) =
        (B + ∑ i, L.base i * (w i : ℕ)) + ∑ j : Fin ws.length, c j * ws[j] := fun c ↦ by
    simp only [SliceLinearSet.eval_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, add_assoc]
    congr 2; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
    have hget : ws[finCongr hlen.symm j] = ∑ i, L.periods[j.val] i * (w i : ℕ) := by simp [ws]
    rw [hget, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let S_c : Set (Fin ws.length → ℕ) :=
    {c | (B + ∑ i, L.base i * (w i : ℕ)) + ∑ j : Fin ws.length, c j * ws[j] = n}
  let S_x : Set (Fin k → ℕ) := {x | x ∈ L.toSet ∧ B + ∑ i, x i * (w i : ℕ) = n}
  let φ : (Fin ws.length → ℕ) → Fin k → ℕ := fun c ↦ L.eval (fun j ↦ c (finCongr hlen.symm j))
  have heq_image : S_x = φ '' S_c := by
    ext x
    simp only [S_x, S_c, φ, Set.mem_ofPred_eq, Set.mem_image, SliceLinearSet.mem_toSet]
    constructor
    · rintro ⟨⟨c, rfl⟩, hwn⟩
      refine ⟨fun j ↦ c (finCongr hlen j), ?_, ?_⟩
      · have hw := hweight (fun j ↦ c (finCongr hlen j))
        have hceq : (fun j ↦ c (finCongr hlen (finCongr hlen.symm j))) = c :=
          funext fun _ ↦ by simp
        rw [hceq] at hw; dsimp only; omega
      · congr 1
    · rintro ⟨c, hcn, rfl⟩
      exact ⟨⟨fun j ↦ c (finCongr hlen.symm j), rfl⟩, by rw [hweight]; exact hcn⟩
  have hinj : Function.Injective φ := fun c₁ c₂ h ↦ funext fun j ↦ by
    have h' := hL.eval_injective h; simpa using congrFun h' (finCongr hlen j)
  rw [show Set.ncard S_x = Nat.card S_c by
    rw [heq_image, Set.ncard_image_of_injective S_c hinj, Nat.card_coe_set_eq]]

/-- Computable `ℕ`-rational expression for the weighted spherical series of `d.toSet ∩ ℕ^k`. -/
def Desc.weightedSphereNRational {k : ℕ} (d : Desc k) (w : Fin k → ℕ+) (B : ℕ) : NRationalExpr :=
  NRationalExpr.listSum (d.toLinearSets.map fun L ↦ L.weightedNRational w B)

theorem Desc.wellFormed_weightedSphereNRational {k : ℕ} (d : Desc k) (w : Fin k → ℕ+) (B : ℕ) :
    (d.weightedSphereNRational w B).WellFormed :=
  NRationalExpr.wellFormed_listSum fun _ he ↦ by
    rcases List.mem_map.mp he with ⟨L, hL, rfl⟩
    exact L.wellFormed_weightedNRational (d.isUnambiguous_toLinearSets L hL) w B

private theorem ncard_list_biUnion {α β : Type*} (l : List α) (S : α → Set β)
    (hfin : ∀ a ∈ l, (S a).Finite)
    (hdisj : l.Pairwise (fun a₁ a₂ ↦ Disjoint (S a₁) (S a₂))) :
    Set.ncard (⋃ a ∈ l, S a) = (l.map fun a ↦ Set.ncard (S a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hU : (⋃ x ∈ a :: rest, S x) = S a ∪ ⋃ x ∈ rest, S x := by ext y; simp
    rw [hU, List.map_cons, List.sum_cons]
    have hrest_fin : (⋃ x ∈ rest, S x).Finite :=
      (List.finite_toSet rest).biUnion fun x hx ↦ hfin x (List.mem_cons_of_mem a hx)
    rw [Set.ncard_union_eq (Set.disjoint_iUnion₂_right.mpr hdisj.1) (hfin a (by simp)) hrest_fin,
      ih (fun x hx ↦ hfin x (by simp [hx])) hdisj.2]

private theorem coeff_list_sum_mk {α : Type*} (l : List α) (f : α → ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (l.map fun a ↦ PowerSeries.mk (fun m ↦ (f a m : ℤ))).sum =
      ((l.map fun a ↦ f a n).sum : ℤ) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, map_add, PowerSeries.coeff_mk, ih, Nat.cast_add]

theorem Desc.eval_weightedSphereNRational {k : ℕ} (d : Desc k) (w : Fin k → ℕ+) (B : ℕ) :
    (d.weightedSphereNRational w B).eval = weightedSphereSeries d.toSet w B := by
  rw [Desc.weightedSphereNRational, NRationalExpr.eval_listSum, List.map_map]
  have hmap : d.toLinearSets.map (NRationalExpr.eval ∘ fun L ↦ L.weightedNRational w B) =
      d.toLinearSets.map fun L ↦
        PowerSeries.mk fun n ↦
          (Set.ncard {x : Fin k → ℕ | x ∈ L.toSet ∧ B + ∑ i, x i * (w i : ℕ) = n} : ℤ) :=
    List.map_congr_left fun L hL ↦ L.eval_weightedNRational (d.isUnambiguous_toLinearSets L hL) w B
  rw [hmap]; ext n; rw [coeff_list_sum_mk, weightedSphereSeries_def, PowerSeries.coeff_mk]; congr 1
  have hset : {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ d.toSet ∧ B + ∑ i, x i * (w i : ℕ) = n} =
      ⋃ L ∈ d.toLinearSets, {x : Fin k → ℕ | x ∈ L.toSet ∧ B + ∑ i, x i * (w i : ℕ) = n} := by
    ext x
    have hmem : (fun i ↦ (x i : ℤ)) ∈ d.toSet ↔ ∃ L ∈ d.toLinearSets, x ∈ L.toSet := by
      have := congrFun (congrArg Membership.mem d.toSet_toLinearSets) x
      simpa [Set.mem_iUnion] using this.symm
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hmem]; tauto
  rw [hset]
  exact (ncard_list_biUnion d.toLinearSets
    (fun L ↦ {x : Fin k → ℕ | x ∈ L.toSet ∧ B + ∑ i, x i * (w i : ℕ) = n})
    (fun L _ ↦ finite_weighted_eq L.toSet w B n)
    (d.pairwise_disjoint_toLinearSets.imp fun h ↦
      Disjoint.mono (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1) h)).symm

/-- Computable `ℕ`-rational expression for the weighted ball (cumulative) series of
`d.toSet ∩ ℕ^k`. -/
def Desc.weightedBallNRational {k : ℕ} (d : Desc k) (w : Fin k → ℕ+) (B : ℕ) : NRationalExpr :=
  (d.weightedSphereNRational w B).cumulExpr

theorem Desc.wellFormed_weightedBallNRational {k : ℕ} (d : Desc k) (w : Fin k → ℕ+) (B : ℕ) :
    (d.weightedBallNRational w B).WellFormed :=
  NRationalExpr.wellFormed_cumulExpr (d.wellFormed_weightedSphereNRational w B)

private theorem list_range_sum_eq_finset (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

theorem Desc.eval_weightedBallNRational {k : ℕ} (d : Desc k) (w : Fin k → ℕ+) (B : ℕ) :
    (d.weightedBallNRational w B).eval = weightedBallSeries d.toSet w B := by
  rw [Desc.weightedBallNRational,
    NRationalExpr.eval_cumulExpr_of_mk
      (fun m ↦ Set.ncard {x : Fin k → ℕ |
        (fun i ↦ (x i : ℤ)) ∈ d.toSet ∧ B + ∑ i, x i * (w i : ℕ) = m})
      (d.eval_weightedSphereNRational w B)]
  ext n; simp only [weightedBallSeries_def, PowerSeries.coeff_mk]; congr 1
  let S : ℕ → Set (Fin k → ℕ) :=
    fun m ↦ {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ d.toSet ∧ B + ∑ i, x i * (w i : ℕ) = m}
  have hU : {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ d.toSet ∧ B + ∑ i, x i * (w i : ℕ) ≤ n} =
      ⋃ m ∈ List.range (n + 1), S m := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_range, exists_prop, S]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨B + ∑ i, x i * (w i : ℕ), by omega, hx, rfl⟩,
      fun ⟨_, hm, hx, heq⟩ ↦ ⟨hx, by omega⟩⟩
  rw [hU, ncard_list_biUnion (List.range (n + 1)) S
    (fun m _ ↦ finite_weighted_eq {x | (fun i ↦ (x i : ℤ)) ∈ d.toSet} w B m)
    (List.nodup_range.imp fun hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne (hx₁.2.symm.trans hx₂.2)),
    list_range_sum_eq_finset]

/-! ### 6. $\ell_1$ Ball Growth Series on $\mathbb{Z}^k$ -/

/-- The $\ell_1$ norm `∑ i, |z i|` on `ℤ^k`. -/
def l1Norm {k : ℕ} (z : Fin k → ℤ) : ℕ :=
  ∑ i, (z i).natAbs

theorem l1Norm_def {k : ℕ} (z : Fin k → ℤ) : l1Norm z = ∑ i, (z i).natAbs := by rfl

/-- The $\ell_1$ ball growth series of a subset `X ⊆ ℤ^k`. -/
noncomputable def l1GrowthSeries {k : ℕ} (X : Set (Fin k → ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Set.ncard {z ∈ X | l1Norm z ≤ n} : ℤ)

theorem l1GrowthSeries_def {k : ℕ} (X : Set (Fin k → ℤ)) :
    l1GrowthSeries X = PowerSeries.mk fun n ↦ (Set.ncard {z ∈ X | l1Norm z ≤ n} : ℤ) := by rfl

private def allSigns : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (allSigns k).map (Fin.cons true) ++ (allSigns k).map (Fin.cons false)

private theorem mem_allSigns : ∀ {k : ℕ} (s : Fin k → Bool), s ∈ allSigns k
  | 0, s => by simp only [allSigns, List.mem_singleton]; funext i; exact i.elim0
  | k + 1, s => by
    simp only [allSigns, List.mem_append, List.mem_map]
    cases hs : s 0
    · exact Or.inr ⟨Fin.tail s, mem_allSigns _, funext fun i ↦
        Fin.cases (by simp [hs]) (fun _ ↦ rfl) i⟩
    · exact Or.inl ⟨Fin.tail s, mem_allSigns _, funext fun i ↦
        Fin.cases (by simp [hs]) (fun _ ↦ rfl) i⟩

private theorem nodup_allSigns : ∀ {k : ℕ}, (allSigns k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
    simp only [allSigns]
    refine List.nodup_append.mpr
      ⟨nodup_allSigns.map fun _ _ h ↦ Fin.cons_right_injective _ h,
       nodup_allSigns.map fun _ _ h ↦ Fin.cons_right_injective _ h, fun s₁ hs₁ s₂ hs₂ heq ↦ ?_⟩
    rcases List.mem_map.mp hs₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨_, _, rfl⟩
    have h0 := congrFun heq 0; simp at h0

private def reflectMat {k : ℕ} (s : Fin k → Bool) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.diagonal fun i ↦ if s i then (1 : ℤ) else -1

private def reflectVec {k : ℕ} (s : Fin k → Bool) : Fin k → ℤ := fun i ↦ if s i then 0 else -1

private def negCount {k : ℕ} (s : Fin k → Bool) : ℕ := ∑ i : Fin k, if s i then 0 else 1

private def orthantEmbed {k : ℕ} (s : Fin k → Bool) (x : Fin k → ℕ) : Fin k → ℤ :=
  (reflectMat s).mulVec (fun i ↦ (x i : ℤ)) + reflectVec s

private theorem orthantEmbed_apply {k : ℕ} (s : Fin k → Bool) (x : Fin k → ℕ) (i : Fin k) :
    orthantEmbed s x i = if s i then (x i : ℤ) else -((x i : ℤ) + 1) := by
  simp only [orthantEmbed, reflectMat, reflectVec, Pi.add_apply, Matrix.mulVec_diagonal]
  cases s i <;> [(simp; ring); simp]

private theorem orthantEmbed_sign {k : ℕ} (s : Fin k → Bool) (x : Fin k → ℕ) (i : Fin k) :
    decide (0 ≤ orthantEmbed s x i) = s i := by
  rw [orthantEmbed_apply]; cases s i <;> [(simp; omega); simp]

private theorem orthantEmbed_l1Norm {k : ℕ} (s : Fin k → Bool) (x : Fin k → ℕ) :
    l1Norm (orthantEmbed s x) = negCount s + ∑ i, x i * ((1 : ℕ+) : ℕ) := by
  simp only [l1Norm, negCount, PNat.val_ofNat, mul_one]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orthantEmbed_apply]; cases s i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h : -((x i : ℤ) + 1) = -((x i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.natAbs_neg, Int.natAbs_natCast]; omega
  · simp

private theorem orthantEmbed_injective {k : ℕ} (s : Fin k → Bool) :
    Function.Injective (orthantEmbed s) := fun x₁ x₂ heq ↦ funext fun i ↦ by
  have hi := congrFun heq i; rw [orthantEmbed_apply, orthantEmbed_apply] at hi
  cases hs : s i <;> simp [hs] at hi <;> omega

private theorem orthantEmbed_surj {k : ℕ} {s : Fin k → Bool} {z : Fin k → ℤ}
    (hsign : ∀ i, decide (0 ≤ z i) = s i) : ∃ x : Fin k → ℕ, orthantEmbed s x = z := by
  refine ⟨fun i ↦ if 0 ≤ z i then (z i).natAbs else (z i).natAbs - 1, funext fun i ↦ ?_⟩
  rw [orthantEmbed_apply, ← hsign i]
  by_cases h0 : 0 ≤ z i
  · simp only [h0, decide_true, ↓reduceIte]; exact Int.natAbs_of_nonneg h0
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have habs : ((z i).natAbs : ℤ) = -z i := Int.ofNat_natAbs_of_nonpos (le_of_lt (lt_of_not_ge h0))
    have hsub : (((z i).natAbs - 1 : ℕ) : ℤ) = ((z i).natAbs : ℤ) - 1 := by omega
    rw [hsub, habs]; ring

/-- Computable `ℕ`-rational expression for the $\ell_1$ ball growth series of `d.toSet ⊆ ℤ^k`. -/
def Desc.l1GrowthNRational {k : ℕ} (d : Desc k) : NRationalExpr :=
  NRationalExpr.listSum <| (allSigns k).map fun s ↦
    (d.preimage (reflectMat s) (reflectVec s)).weightedBallNRational (fun _ ↦ 1) (negCount s)

theorem Desc.wellFormed_l1GrowthNRational {k : ℕ} (d : Desc k) : d.l1GrowthNRational.WellFormed :=
  NRationalExpr.wellFormed_listSum fun _ he ↦ by
    rcases List.mem_map.mp he with ⟨s, _, rfl⟩
    exact (d.preimage (reflectMat s) (reflectVec s)).wellFormed_weightedBallNRational _ _

theorem Desc.eval_l1GrowthNRational {k : ℕ} (d : Desc k) :
    d.l1GrowthNRational.eval = l1GrowthSeries d.toSet := by
  have himg_eq : ∀ (s : Fin k → Bool) (n : ℕ),
      orthantEmbed s ''
        {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈ (d.preimage (reflectMat s) (reflectVec s)).toSet ∧
          negCount s + ∑ i, x i * ((1 : ℕ+) : ℕ) ≤ n} =
        {z ∈ d.toSet | l1Norm z ≤ n ∧ ∀ i, decide (0 ≤ z i) = s i} := fun s n ↦ by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Desc.toSet_preimage, Set.mem_preimage]
    constructor
    · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
      exact ⟨hx, by rw [orthantEmbed_l1Norm]; exact hle, orthantEmbed_sign s x⟩
    · rintro ⟨hz, hle, hsign⟩; rcases orthantEmbed_surj hsign with ⟨x, hxz⟩
      exact ⟨x, ⟨show orthantEmbed s x ∈ d.toSet from hxz ▸ hz,
        by rw [← orthantEmbed_l1Norm s x, hxz]; exact hle⟩, hxz⟩
  rw [Desc.l1GrowthNRational, NRationalExpr.eval_listSum, List.map_map]
  have hmap : (allSigns k).map (NRationalExpr.eval ∘ fun s ↦
      (d.preimage (reflectMat s) (reflectVec s)).weightedBallNRational (fun _ ↦ 1) (negCount s)) =
      (allSigns k).map fun s ↦
        PowerSeries.mk fun n ↦
          (Set.ncard {z ∈ d.toSet | l1Norm z ≤ n ∧ ∀ i, decide (0 ≤ z i) = s i} : ℤ) := by
    refine List.map_congr_left fun s _ ↦ ?_
    change ((d.preimage (reflectMat s) (reflectVec s)).weightedBallNRational
      (fun _ ↦ 1) (negCount s)).eval = _
    rw [Desc.eval_weightedBallNRational, weightedBallSeries_def]
    ext n; simp only [PowerSeries.coeff_mk]; congr 1
    rw [← himg_eq s n, Set.ncard_image_of_injective _ (orthantEmbed_injective s)]
  rw [hmap]; ext n; rw [coeff_list_sum_mk, l1GrowthSeries_def, PowerSeries.coeff_mk]; congr 1
  let O : (Fin k → Bool) → Set (Fin k → ℤ) :=
    fun s ↦ {z ∈ d.toSet | l1Norm z ≤ n ∧ ∀ i, decide (0 ≤ z i) = s i}
  have hU : {z ∈ d.toSet | l1Norm z ≤ n} = ⋃ s ∈ allSigns k, O s := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, O]
    exact ⟨fun ⟨hz, hle⟩ ↦ ⟨fun i ↦ decide (0 ≤ z i), mem_allSigns _, hz, hle, fun _ ↦ rfl⟩,
      fun ⟨_, _, hz, hle, _⟩ ↦ ⟨hz, hle⟩⟩
  have hfin : ∀ s ∈ allSigns k, (O s).Finite := fun s _ ↦ by
    rw [show O s = orthantEmbed s '' _ from (himg_eq s n).symm]
    exact (finite_weighted_le {x : Fin k → ℕ | (fun i ↦ (x i : ℤ)) ∈
      (d.preimage (reflectMat s) (reflectVec s)).toSet} (fun _ ↦ 1) (negCount s) n).image _
  rw [hU, ncard_list_biUnion (allSigns k) O hfin (nodup_allSigns.imp fun hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne (funext fun i ↦ (hz₁.2.2 i).symm.trans (hz₂.2.2 i)))]

/-! ### 7. Headline $\mathbb{N}$-Rationality Theorems (Benson's Theorem) -/

/-- Every polyhedral subset of `ℤ^k` has an `ℕ`-rational weighted spherical series on `ℕ^k`. -/
theorem IsPolyhedral.isNRational_weightedSphereSeries {k : ℕ} {X : Set (Fin k → ℤ)}
    (hX : IsPolyhedral X) (w : Fin k → ℕ+) (B : ℕ) : IsNRational (weightedSphereSeries X w B) := by
  rcases isPolyhedral_iff.mp hX with ⟨d, rfl⟩
  rw [← d.eval_weightedSphereNRational w B]
  exact (d.wellFormed_weightedSphereNRational w B).isNRational_eval

/-- Every polyhedral subset of `ℤ^k` has an `ℕ`-rational weighted ball series on `ℕ^k`. -/
theorem IsPolyhedral.isNRational_weightedBallSeries {k : ℕ} {X : Set (Fin k → ℤ)}
    (hX : IsPolyhedral X) (w : Fin k → ℕ+) (B : ℕ) : IsNRational (weightedBallSeries X w B) := by
  rcases isPolyhedral_iff.mp hX with ⟨d, rfl⟩
  rw [← d.eval_weightedBallNRational w B]
  exact (d.wellFormed_weightedBallNRational w B).isNRational_eval

/-- Benson's theorem: every polyhedral subset of `ℤ^k` has an `ℕ`-rational $\ell_1$ ball growth
series. -/
theorem IsPolyhedral.isNRational_l1GrowthSeries {k : ℕ} {X : Set (Fin k → ℤ)}
    (hX : IsPolyhedral X) : IsNRational (l1GrowthSeries X) := by
  rcases isPolyhedral_iff.mp hX with ⟨d, rfl⟩
  rw [← d.eval_l1GrowthNRational]; exact d.wellFormed_l1GrowthNRational.isNRational_eval

end PolyhedralSet
