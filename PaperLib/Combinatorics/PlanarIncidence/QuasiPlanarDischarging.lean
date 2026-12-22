module

public import PaperLib.Combinatorics.PlanarIncidence.GeometricDrawing
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.PlanarIncidence.QuasiPlanarArrangement
import PaperLib.Combinatorics.PlanarIncidence.StraightLineEuler
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient

/-!
# Linear Edge Bound for Quasi-Planar Straight-Line Drawings

This module proves under standard Lean axioms that any general-position straight-line drawing of a
finite simple graph with no three pairwise crossing edges has at most `10 * |V|` edges, and
consequently any drawing with at least `11 * |V|` edges on a nonempty vertex set contains three
pairwise crossing edges (the Agarwal–Aronov–Pach–Pollack–Sharir linear threshold).

The proof reduces by strong induction on `|V|` to minimum degree at least `11`, forms the planar
straight-line arrangement graph `SimpleGraph.arrangementGraph G ν` equipped with its canonical
counterclockwise rotation scheme `SimpleGraph.geomCCWRotationScheme`, applies Euler's formula
(`SimpleGraph.isPlanarMap_geomCCWRotationScheme`), and discharges integer face charges via
injective ray-monotone tunnels through 0-vertex quadrilaterals.

## Main declarations

- `SimpleGraph.ncard_edgeSet_le_ten_mul_card_of_no_three_edgesCross`: a finite simple graph with a
  general-position straight-line drawing having no three pairwise crossing edges satisfies
  `G.edgeSet.ncard ≤ 10 * Fintype.card V`.
- `SimpleGraph.exists_three_pairwise_edgesCross_of_eleven_mul`: a finite simple graph on a nonempty
  vertex set with a general-position straight-line drawing and at least `11 * |V|` edges contains
  three pairwise crossing edges.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Complex Ray Algebra and Crossing-Vertex Rotation Helpers -/

section ComplexRayHelpers

private lemma dart_ext {W : Type u} {H : SimpleGraph W} {d₁ d₂ : H.Dart}
    (h1 : d₁.fst = d₂.fst) (h2 : d₁.snd = d₂.snd) : d₁ = d₂ := by
  rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩
  rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
  cases h1; cases h2; rfl

private lemma perm_apply_inv {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

private lemma fst_rot_inv {W : Type u} {H : SimpleGraph W}
    (R : H.RotationScheme) (d : H.Dart) : (R.rot⁻¹ d).fst = d.fst :=
  R.fst_rot_symm d

private lemma im_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  simp [Complex.mul_im]

private lemma im_mul_conj_antisymm (z w : ℂ) :
    (z * starRingEnd ℂ w).im = -(w * starRingEnd ℂ z).im := by
  have h := Complex.conj_im (w * starRingEnd ℂ z)
  rw [map_mul, Complex.conj_conj, mul_comm] at h
  linarith

private lemma im_mul_conj_self (z : ℂ) : (z * starRingEnd ℂ z).im = 0 := by
  rw [Complex.mul_conj]; simp

private lemma ne_zero_of_im_mul_conj_ne_zero {u₁ u₂ : ℂ}
    (h : (u₂ * starRingEnd ℂ u₁).im ≠ 0) : u₁ ≠ 0 ∧ u₂ ≠ 0 :=
  ⟨fun h1 ↦ h (by simp [h1]), fun h2 ↦ h (by simp [h2])⟩

private lemma ray_param_unique {v u : ℂ} (hu : u ≠ 0) {t₁ t₂ : ℝ}
    (h : v + (t₁ : ℂ) * u = v + (t₂ : ℂ) * u) : t₁ = t₂ := by
  have hsub : ((t₁ - t₂ : ℝ) : ℂ) * u = 0 := by push_cast; linear_combination h
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hu))

private lemma ray_disjoint_of_im_mul_conj_ne_zero {v u₁ u₂ : ℂ}
    (h : (u₂ * starRingEnd ℂ u₁).im ≠ 0) {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) :
    v + (s₁ : ℂ) * u₁ ≠ v + (s₂ : ℂ) * u₂ := by
  intro heq
  have hmul : (s₂ : ℂ) * (u₂ * starRingEnd ℂ u₁) = (s₁ : ℂ) * (u₁ * starRingEnd ℂ u₁) := by
    have hsub : (s₂ : ℂ) * u₂ = (s₁ : ℂ) * u₁ := by linear_combination -heq
    calc
      (s₂ : ℂ) * (u₂ * starRingEnd ℂ u₁) = ((s₂ : ℂ) * u₂) * starRingEnd ℂ u₁ := by ring
      _ = ((s₁ : ℂ) * u₁) * starRingEnd ℂ u₁ := by rw [hsub]
      _ = (s₁ : ℂ) * (u₁ * starRingEnd ℂ u₁) := by ring
  have him := congrArg Complex.im hmul
  rw [im_ofReal_mul, im_ofReal_mul, im_mul_conj_self, mul_zero] at him
  exact h ((mul_eq_zero.mp him).resolve_left hs₂.ne')

private lemma ray_advance_of_mem_openSegment {v u x y z : ℂ} {t s : ℝ}
    (hx : x = v + (t : ℂ) * u) (hy : y = v + (s : ℂ) * u) (hts : t < s)
    (hseg : y ∈ openSegment ℝ x z) :
    ∃ s' : ℝ, s < s' ∧ z = v + (s' : ℂ) * u := by
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨(s - a * t) / b, ?_, ?_⟩
  · rw [lt_div_iff₀ hb]
    have hdiff : s - a * t - s * b = a * (s - t) := by rw [show b = 1 - a by linarith]; ring
    linarith [mul_pos ha (sub_pos.mpr hts)]
  · have hcomb' : (a : ℂ) * x + (b : ℂ) * z = y := by simpa [Complex.real_smul] using hcomb
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [hx, hy] at hcomb'
    have hbz : (b : ℂ) * z = (b : ℂ) * v + ((s - a * t : ℝ) : ℂ) * u := by
      push_cast; linear_combination hcomb' - v * habc
    apply mul_left_cancel₀ hbc
    rw [hbz, mul_add, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hbc]

private noncomputable def rayParam (v u z : ℂ) : ℝ :=
  ((z - v) * starRingEnd ℂ u).re / Complex.normSq u

private lemma rayParam_apply {v u : ℂ} (hu : u ≠ 0) (t : ℝ) :
    rayParam v u (v + (t : ℂ) * u) = t := by
  have hns : Complex.normSq u ≠ 0 := (Complex.normSq_pos.mpr hu).ne'
  simp only [rayParam, add_sub_cancel_left, mul_assoc, Complex.mul_conj, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_div_cancel_right₀ t hns

private lemma sub_eq_neg_mul_of_mem_openSegment' {x a b : ℂ} (h : x ∈ openSegment ℝ a b) :
    ∃ c : ℝ, 0 < c ∧ b - x = -(c : ℂ) * (a - x) := by
  rcases h with ⟨s, t, hs, ht, hst, hcomb⟩
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hstc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
  have hcomb' : (s : ℂ) * a + (t : ℂ) * b = x := by simpa [Complex.real_smul] using hcomb
  refine ⟨s / t, div_pos hs ht, ?_⟩
  apply mul_left_cancel₀ htc
  rw [Complex.ofReal_div]
  have h1 : (t : ℂ) * (-(s / t : ℂ) * (a - x)) = -(s : ℂ) * (a - x) := by field_simp [htc]
  rw [h1]; linear_combination hcomb' - x * hstc

private lemma im_mul_conj_swap_endpoints {a b c : ℂ}
    (h : ((b - a) * starRingEnd ℂ (c - a)).im ≠ 0) :
    ((a - b) * starRingEnd ℂ (c - b)).im ≠ 0 := by
  have hsplit : (a - b) * starRingEnd ℂ (c - b) =
      -((b - a) * starRingEnd ℂ (c - a)) + (b - a) * starRingEnd ℂ (b - a) := by
    rw [show c - b = (c - a) - (b - a) by ring, map_sub]; ring
  rw [hsplit, Complex.add_im, Complex.neg_im, im_mul_conj_self, add_zero]
  exact neg_ne_zero.mpr h

private lemma im_mul_conj_openSegment_factor {x a₁ b₁ a₂ : ℂ} (h₁ : x ∈ openSegment ℝ a₁ b₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ((b₁ - a₁) * starRingEnd ℂ (a₂ - a₁)).im =
        (c₁ + 1) * ((a₂ - x) * starRingEnd ℂ (a₁ - x)).im := by
  obtain ⟨c₁, hc₁, hb₁⟩ := sub_eq_neg_mul_of_mem_openSegment' h₁
  refine ⟨c₁, hc₁, ?_⟩
  have hba : b₁ - a₁ = -((c₁ + 1 : ℝ) : ℂ) * (a₁ - x) := by
    rw [show b₁ - a₁ = (b₁ - x) - (a₁ - x) by ring, hb₁]; push_cast; ring
  rw [hba, show a₂ - a₁ = (a₂ - x) - (a₁ - x) by ring, map_sub]
  have hsplit : -((c₁ + 1 : ℝ) : ℂ) * (a₁ - x) * (starRingEnd ℂ (a₂ - x) - starRingEnd ℂ (a₁ - x)) =
      -((c₁ + 1 : ℝ) : ℂ) * ((a₁ - x) * starRingEnd ℂ (a₂ - x)) +
        ((c₁ + 1 : ℝ) : ℂ) * ((a₁ - x) * starRingEnd ℂ (a₁ - x)) := by ring
  rw [hsplit, Complex.add_im, im_ofReal_mul, im_mul_conj_self, mul_zero, add_zero,
    neg_mul, Complex.neg_im, im_ofReal_mul, im_mul_conj_antisymm (a₁ - x) (a₂ - x)]
  ring

private lemma im_mul_conj_swap_segments {x a₁ b₁ a₂ b₂ : ℂ}
    (h₁ : x ∈ openSegment ℝ a₁ b₁) (h₂ : x ∈ openSegment ℝ a₂ b₂)
    (h : ((b₁ - a₁) * starRingEnd ℂ (a₂ - a₁)).im ≠ 0) :
    ((b₂ - a₂) * starRingEnd ℂ (a₁ - a₂)).im ≠ 0 := by
  obtain ⟨c₁, hc₁, hrel₁⟩ := im_mul_conj_openSegment_factor (a₂ := a₂) h₁
  obtain ⟨c₂, hc₂, hrel₂⟩ := im_mul_conj_openSegment_factor (a₂ := a₁) h₂
  rw [hrel₁] at h
  rw [hrel₂, im_mul_conj_antisymm (a₁ - x) (a₂ - x)]
  exact mul_ne_zero (by linarith) (neg_ne_zero.mpr (mul_ne_zero_iff.mp h).2)

private lemma im_sub_mul_conj_sub_eq_neg {v x₁ x₂ : ℂ} :
    ((x₂ - x₁) * starRingEnd ℂ (v - x₁)).im = -((x₂ - v) * starRingEnd ℂ (x₁ - v)).im := by
  have hsplit : (x₂ - x₁) * starRingEnd ℂ (v - x₁) =
      -((x₂ - v) * starRingEnd ℂ (x₁ - v)) + (x₁ - v) * starRingEnd ℂ (x₁ - v) := by
    rw [show x₂ - x₁ = (x₂ - v) - (x₁ - v) by ring, show v - x₁ = -(x₁ - v) by ring, map_neg]
    ring
  rw [hsplit, Complex.add_im, Complex.neg_im, im_mul_conj_self, add_zero]

private lemma arrangementGraph_isStraightLinePlanarDrawing {V : Type u}
    {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) :
    (arrangementGraph G ν).IsStraightLinePlanarDrawing Subtype.val :=
  (isStraightLinePlanarDrawing_iff _ _).mpr
    ⟨Subtype.val_injective,
      fun u v huv w ↦ arrangementGraph_vertex_notMem_openSegment hD u v huv w,
      fun u v u' v' huv huv' hne ↦
        arrangementGraph_disjoint_openSegment hD u v u' v' huv huv' hne⟩

private lemma crossing_rot_sq {V : Type u} [Finite V]
    {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    (hfin : Finite (arrangementVertexSet G ν))
    (hP : (arrangementGraph G ν).IsStraightLinePlanarDrawing Subtype.val)
    (d : (arrangementGraph G ν).Dart) (hx : d.fst.val ∈ crossingPointSet G ν) :
    let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
    d.fst.val ∈ openSegment ℝ d.snd.val (R.rot (R.rot d)).snd.val ∧
      0 < (((R.rot d).snd.val - d.fst.val) * starRingEnd ℂ (d.snd.val - d.fst.val)).im := by
  let _ := hfin; intro R
  obtain ⟨a₁, b₁, a₂, b₂, _, _, _, _, _, _, hnbr, hopp₁, hopp₂, hnc, _⟩ :=
    arrangementGraph_crossing_neighbors hD hno3 d.fst hx
  have hcase : ∀ {p q r s : arrangementVertexSet G ν},
      d.snd = p →
      (∀ t, (arrangementGraph G ν).Adj d.fst t ↔ t = p ∨ t = q ∨ t = r ∨ t = s) →
      d.fst.val ∈ openSegment ℝ p.val q.val → d.fst.val ∈ openSegment ℝ r.val s.val →
      ((q.val - p.val) * starRingEnd ℂ (r.val - p.val)).im ≠ 0 →
      d.fst.val ∈ openSegment ℝ d.snd.val (R.rot (R.rot d)).snd.val ∧
        0 < (((R.rot d).snd.val - d.fst.val) * starRingEnd ℂ (d.snd.val - d.fst.val)).im := by
    intro p q r s h hnbr' hpq hrs hnc'
    have hcf := geomCCWRotationScheme_crossing_four hP hnbr' hpq hrs hnc'
    have hd : d = ⟨(d.fst, p), (hnbr' p).mpr (Or.inl rfl)⟩ := dart_ext rfl h
    rw [hd, hcf.1]; exact ⟨hpq, hcf.2⟩
  rcases (hnbr d.snd).mp d.adj with h | h | h | h
  · exact hcase h hnbr hopp₁ hopp₂ hnc
  · exact hcase h (fun t ↦ by rw [hnbr t]; tauto) (openSegment_symm ℝ a₁.val b₁.val ▸ hopp₁) hopp₂
      (im_mul_conj_swap_endpoints hnc)
  · exact hcase h (fun t ↦ by rw [hnbr t]; tauto) hopp₂ hopp₁
      (im_mul_conj_swap_segments hopp₁ hopp₂ hnc)
  · exact hcase h (fun t ↦ by rw [hnbr t]; tauto) (openSegment_symm ℝ a₂.val b₂.val ▸ hopp₂) hopp₁
      (im_mul_conj_swap_endpoints (im_mul_conj_swap_segments hopp₁ hopp₂ hnc))

private lemma facePerm_inv_eq {W : Type u} {H : SimpleGraph W}
    (R : H.RotationScheme) (d : H.Dart) : R.facePerm⁻¹ d = (R.rot⁻¹ d).symm := by
  apply R.facePerm.injective
  simp [RotationScheme.facePerm_apply]

private lemma fst_facePerm_inv {W : Type u} {H : SimpleGraph W}
    (R : H.RotationScheme) (d : H.Dart) : (R.facePerm⁻¹ d).fst = (R.rot⁻¹ d).snd := by
  rw [facePerm_inv_eq]; rfl

end ComplexRayHelpers

/-! ### 2. Permutation Orbit Structure for Minimum-Degree-2 Rotation Schemes -/

section OrbitStructure

variable {W : Type u} {H : SimpleGraph W}

private abbrev FaceOrbit (R : H.RotationScheme) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

private noncomputable def orbitDarts (R : H.RotationScheme) [Fintype H.Dart]
    (O : FaceOrbit R) : Finset H.Dart :=
  @Finset.filter H.Dart (fun d ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d = O)
    (Classical.decPred _) Finset.univ

private lemma mem_orbitDarts_iff (R : H.RotationScheme) [Fintype H.Dart]
    {O : FaceOrbit R} {d : H.Dart} :
    d ∈ orbitDarts R O ↔ Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d = O := by
  simp [orbitDarts]

private lemma quotient_mk_facePerm (R : H.RotationScheme) (d : H.Dart) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) (R.facePerm d) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d :=
  Quotient.sound ⟨-1, by rw [zpow_neg_one]; exact R.facePerm.symm_apply_apply d⟩

private lemma quotient_mk_facePerm_inv (R : H.RotationScheme) (d : H.Dart) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) (R.facePerm⁻¹ d) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d :=
  Quotient.sound ⟨1, by rw [zpow_one]; exact perm_apply_inv R.facePerm d⟩

private lemma mem_orbitDarts_facePerm (R : H.RotationScheme) [Fintype H.Dart]
    {O : FaceOrbit R} {d : H.Dart} (hd : d ∈ orbitDarts R O) :
    R.facePerm d ∈ orbitDarts R O := by
  rw [mem_orbitDarts_iff, quotient_mk_facePerm]; exact (mem_orbitDarts_iff R).mp hd

private lemma mem_orbitDarts_facePerm_inv (R : H.RotationScheme) [Fintype H.Dart]
    {O : FaceOrbit R} {d : H.Dart} (hd : d ∈ orbitDarts R O) :
    R.facePerm⁻¹ d ∈ orbitDarts R O := by
  rw [mem_orbitDarts_iff, quotient_mk_facePerm_inv]; exact (mem_orbitDarts_iff R).mp hd

private lemma zpow_mul_apply_eq_self {α : Type*} (f : Equiv.Perm α) {x : α} {k : ℕ}
    (hk : (f ^ k) x = x) (q : ℤ) : (f ^ ((k : ℤ) * q)) x = x := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hk, ih]
  | pred n ih =>
    have hinv : (f ^ (-(k : ℤ))) x = x := by
      rw [zpow_neg, zpow_natCast]; exact Equiv.Perm.inv_eq_iff_eq.mpr hk.symm
    rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply, ← zpow_neg, hinv, ih]

private lemma exists_lt_of_sameCycle_of_pow_eq {α : Type*} {f : Equiv.Perm α} {x y : α}
    {k : ℕ} (hkpos : 0 < k) (hk : (f ^ k) x = x) (hsc : f.SameCycle x y) :
    ∃ i < k, (f ^ i) x = y := by
  rcases hsc with ⟨m, rfl⟩
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hkpos
  let r : ℤ := m % (k : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg m hk0.ne'
  have hrk : r < (k : ℤ) := Int.emod_lt_of_pos m hk0
  refine ⟨r.toNat, by omega, ?_⟩
  have hdiv : m = (k : ℤ) * (m / (k : ℤ)) + r := (Int.mul_ediv_add_emod m (k : ℤ)).symm
  rw [← zpow_natCast, Int.toNat_of_nonneg hr0]
  conv_rhs => rw [hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_mul_apply_eq_self f hk]

private lemma facePerm_ne_self (R : H.RotationScheme) (d : H.Dart) : R.facePerm d ≠ d := by
  intro h
  have hfst := congrArg (fun e : H.Dart ↦ e.fst) h
  rw [R.fst_facePerm] at hfst
  exact H.ne_of_adj d.adj hfst.symm

private lemma facePerm_sq_ne_self [Fintype W] [DecidableRel H.Adj] (R : H.RotationScheme)
    (hdeg : ∀ w : W, 2 ≤ H.degree w) (d : H.Dart) : R.facePerm (R.facePerm d) ≠ d := by
  classical
  intro h
  have h1 : (R.facePerm d).fst = d.snd := R.fst_facePerm d
  have h2 : (R.facePerm d).snd = d.fst := by
    have := congrArg (fun e : H.Dart ↦ e.fst) h; rwa [R.fst_facePerm] at this
  have hsymm : R.facePerm d = d.symm := dart_ext h1 h2
  have hfix : R.rot d.symm = d.symm := by rw [← R.facePerm_apply, hsymm]
  have hcard : 2 ≤ (H.neighborFinset d.snd).card := hdeg d.snd
  have hex : ∃ w ∈ H.neighborFinset d.snd, w ≠ d.fst := by
    by_contra hnone; push Not at hnone
    have hle := Finset.card_le_card (s := H.neighborFinset d.snd) (t := {d.fst})
      (fun w hw ↦ by simp [hnone w hw])
    rw [Finset.card_singleton] at hle; omega
  obtain ⟨w, hw, hwne⟩ := hex
  let e : H.Dart := ⟨(d.snd, w), (mem_neighborFinset H d.snd w).mp hw⟩
  rcases R.sameCycle_of_fst_eq (d₁ := d.symm) (d₂ := e) rfl with ⟨m, hm⟩
  have hpowm : (R.rot ^ m) d.symm = d.symm := by
    simpa using zpow_mul_apply_eq_self R.rot (by simpa using hfix : (R.rot ^ (1 : ℕ)) d.symm = _) m
  rw [hpowm] at hm
  exact hwne (congrArg (fun e : H.Dart ↦ e.snd) hm.symm)

private lemma three_darts_subset [Fintype W] [DecidableRel H.Adj] [DecidableEq H.Dart]
    (R : H.RotationScheme) [Fintype H.Dart]
    (hdeg : ∀ w : W, 2 ≤ H.degree w) {O : FaceOrbit R} {d : H.Dart} (hd : d ∈ orbitDarts R O) :
    ({d, R.facePerm d, R.facePerm (R.facePerm d)} : Finset H.Dart) ⊆ orbitDarts R O ∧
      ({d, R.facePerm d, R.facePerm (R.facePerm d)} : Finset H.Dart).card = 3 := by
  have hd1 := mem_orbitDarts_facePerm R hd
  have hd2 := mem_orbitDarts_facePerm R hd1
  have h01 : d ≠ R.facePerm d := (facePerm_ne_self R d).symm
  have h02 : d ≠ R.facePerm (R.facePerm d) := (facePerm_sq_ne_self R hdeg d).symm
  have h12 : R.facePerm d ≠ R.facePerm (R.facePerm d) := fun h ↦ h01 (R.facePerm.injective h)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h12),
      Finset.card_singleton]

private lemma three_le_card_orbitDarts [Fintype W] [DecidableRel H.Adj]
    (R : H.RotationScheme) [Fintype H.Dart]
    (hdeg : ∀ w : W, 2 ≤ H.degree w) (O : FaceOrbit R) :
    3 ≤ (orbitDarts R O).card := by
  classical
  obtain ⟨d, rfl⟩ := Quotient.exists_rep O
  obtain ⟨hsub, hcard3⟩ := three_darts_subset R hdeg ((mem_orbitDarts_iff R).mpr rfl)
  exact hcard3 ▸ Finset.card_le_card hsub

private lemma orbitDarts_card_eq_three_props [Fintype W] [DecidableRel H.Adj]
    (R : H.RotationScheme) [Fintype H.Dart]
    (hdeg : ∀ w : W, 2 ≤ H.degree w) {O : FaceOrbit R} {d : H.Dart}
    (hd : d ∈ orbitDarts R O) (hcard : (orbitDarts R O).card = 3) :
    R.facePerm (R.facePerm (R.facePerm d)) = d ∧ R.facePerm (R.facePerm d) = R.facePerm⁻¹ d := by
  classical
  obtain ⟨hsub, hcard3⟩ := three_darts_subset R hdeg hd
  have heq : orbitDarts R O = {d, R.facePerm d, R.facePerm (R.facePerm d)} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hd3mem : R.facePerm (R.facePerm (R.facePerm d)) ∈
      ({d, R.facePerm d, R.facePerm (R.facePerm d)} : Finset H.Dart) :=
    heq ▸ mem_orbitDarts_facePerm R (mem_orbitDarts_facePerm R (mem_orbitDarts_facePerm R hd))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd3mem
  have hd3 : R.facePerm (R.facePerm (R.facePerm d)) = d := by
    rcases hd3mem with h | h | h
    · exact h
    · exact absurd (R.facePerm.injective h) (facePerm_sq_ne_self R hdeg d)
    · exact absurd (R.facePerm.injective (R.facePerm.injective h)) (facePerm_ne_self R d)
  exact ⟨hd3, R.facePerm.injective (by rw [perm_apply_inv, hd3])⟩

private lemma orbitDarts_card_eq_four_props [Fintype W] [DecidableRel H.Adj]
    (R : H.RotationScheme) [Fintype H.Dart]
    (hdeg : ∀ w : W, 2 ≤ H.degree w) {O : FaceOrbit R} {d : H.Dart}
    (hd : d ∈ orbitDarts R O) (hcard : (orbitDarts R O).card = 4) :
    R.facePerm (R.facePerm (R.facePerm d)) = R.facePerm⁻¹ d ∧
      R.facePerm (R.facePerm d) ∈ orbitDarts R O ∧
      R.facePerm⁻¹ d ∈ orbitDarts R O := by
  classical
  obtain ⟨hsub3, hcard3⟩ := three_darts_subset R hdeg hd
  have hd2 := mem_orbitDarts_facePerm R (mem_orbitDarts_facePerm R hd)
  have hd3 := mem_orbitDarts_facePerm R hd2
  have h01 : d ≠ R.facePerm d := (facePerm_ne_self R d).symm
  have h02 : d ≠ R.facePerm (R.facePerm d) := (facePerm_sq_ne_self R hdeg d).symm
  have h03 : d ≠ R.facePerm (R.facePerm (R.facePerm d)) := by
    intro h3eq
    have hpow3 : (R.facePerm ^ (3 : ℕ)) d = d := by
      simpa [pow_succ, Equiv.Perm.mul_apply] using h3eq.symm
    have hsub : orbitDarts R O ⊆ {d, R.facePerm d, R.facePerm (R.facePerm d)} := by
      intro x hx
      obtain ⟨i, hi, hix⟩ := exists_lt_of_sameCycle_of_pow_eq (by omega : 0 < 3) hpow3
        (Quotient.exact (((mem_orbitDarts_iff R).mp hd).trans ((mem_orbitDarts_iff R).mp hx).symm))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases i
      · exact Or.inl (by simpa using hix.symm)
      · exact Or.inr (Or.inl (by simpa using hix.symm))
      · exact Or.inr (Or.inr (by simpa [pow_two, Equiv.Perm.mul_apply] using hix.symm))
    have hle := Finset.card_le_card hsub; omega
  let S : Finset H.Dart :=
    insert (R.facePerm (R.facePerm (R.facePerm d))) {d, R.facePerm d, R.facePerm (R.facePerm d)}
  have hcardS : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h03.symm, fun h ↦ h02 (R.facePerm.injective h.symm),
        fun h ↦ h01 (R.facePerm.injective (R.facePerm.injective h.symm))⟩), hcard3]
  have hsub4 : S ⊆ orbitDarts R O := Finset.insert_subset_iff.mpr ⟨hd3, hsub3⟩
  have heq : orbitDarts R O = S := (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
  have hd4mem : R.facePerm (R.facePerm (R.facePerm (R.facePerm d))) ∈ S :=
    heq ▸ mem_orbitDarts_facePerm R hd3
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd4mem
  have hd4 : R.facePerm (R.facePerm (R.facePerm (R.facePerm d))) = d := by
    rcases hd4mem with h | h | h | h
    · exact absurd (R.facePerm.injective (R.facePerm.injective (R.facePerm.injective h))).symm h01
    · exact h
    · exact absurd (R.facePerm.injective h).symm h03
    · exact absurd (R.facePerm.injective (R.facePerm.injective h)).symm h02
  exact ⟨R.facePerm.injective (by rw [perm_apply_inv, hd4]), hd2, mem_orbitDarts_facePerm_inv R hd⟩

end OrbitStructure

/-! ### 3. Arrangement Graph Euler Inequality and Face-Charge Identity -/

section ArrangementDischarging

variable {V : Type u} {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}

private lemma arrangementGraph_degree_crossing [Finite V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Fintype (arrangementVertexSet G ν)] [DecidableRel (arrangementGraph G ν).Adj]
    (x : arrangementVertexSet G ν) (hx : x.val ∈ crossingPointSet G ν) :
    (arrangementGraph G ν).degree x = 4 := by
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset]
  convert arrangementGraph_ncard_neighborSet_crossing hD hno3 x hx using 2
  ext q; simp

private lemma arrangementGraph_two_le_degree [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Fintype (arrangementVertexSet G ν)] [DecidableRel (arrangementGraph G ν).Adj]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (w : arrangementVertexSet G ν) :
    2 ≤ (arrangementGraph G ν).degree w := by
  by_cases hx : w.val ∈ crossingPointSet G ν
  · rw [arrangementGraph_degree_crossing hD hno3 w hx]; omega
  · rcases mem_arrangementVertexSet_iff.mp w.property with ⟨v, hv⟩ | hx'
    · have hw : w = ⟨planarToComplex (ν v), planarToComplex_mem_arrangementVertexSet G ν v⟩ :=
        Subtype.ext hv.symm
      rw [hw, arrangementGraph_degree_original hD v]; exact hdeg v
    · exact absurd hx' hx

private lemma arrangementGraph_isoCount_zero [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    isoCount (arrangementGraph G ν) = 0 := by
  classical
  have : Finite (arrangementVertexSet G ν) := (finite_arrangementVertexSet hD).to_subtype
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  have hempty : IsEmpty {w : arrangementVertexSet G ν // ∀ q, ¬ (arrangementGraph G ν).Adj w q} :=
    ⟨fun ⟨w, hw⟩ ↦ by
      have h2 := arrangementGraph_two_le_degree hD hno3 hdeg w
      have h0 : (arrangementGraph G ν).degree w = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact fun q hq ↦ hw q ((mem_neighborFinset _ _ _).mp hq)
      omega⟩
  change Nat.card {w : arrangementVertexSet G ν // ∀ q, ¬ (arrangementGraph G ν).Adj w q} = 0
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

private lemma arrangementGraph_euler_ineq [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hfin : Finite (arrangementVertexSet G ν))
    (hP : (arrangementGraph G ν).IsStraightLinePlanarDrawing Subtype.val) :
    (G.edgeSet.ncard : ℤ) + ((crossingPointSet G ν).ncard : ℤ) - (Fintype.card V : ℤ) ≤
      (permOrbitCount (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP).facePerm : ℤ)
        := by
  let _ := hfin
  let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
  have heuler : (Nat.card (arrangementVertexSet G ν) : ℤ) -
      (Nat.card (arrangementGraph G ν).edgeSet : ℤ) + (R.faceCount : ℤ) =
      2 * (compCount (arrangementGraph G ν) : ℤ) :=
    isPlanarMap_geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
  have hV : Nat.card (arrangementVertexSet G ν) =
      Fintype.card V + (crossingPointSet G ν).ncard := by
    rw [Nat.card_coe_set_eq, ncard_arrangementVertexSet hD]
  have hE : Nat.card (arrangementGraph G ν).edgeSet =
      G.edgeSet.ncard + 2 * (crossingPointSet G ν).ncard := by
    rw [Nat.card_coe_set_eq, ncard_edgeSet_arrangementGraph hD hno3]
  have hF : R.faceCount = permOrbitCount R.facePerm := by
    change permOrbitCount R.facePerm + isoCount (arrangementGraph G ν) = permOrbitCount R.facePerm
    rw [arrangementGraph_isoCount_zero hD hno3 hdeg, add_zero]
  have hcomp : (0 : ℤ) ≤ 2 * (compCount (arrangementGraph G ν) : ℤ) := by positivity
  rw [hV, hE, hF] at heuler; push_cast at heuler; linarith

private lemma card_darts_fst_eq {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableEq W] [Fintype H.Dart] (w : W) :
    (Finset.univ.filter (fun d : H.Dart ↦ d.fst = w)).card = H.degree w := by
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun d _ ↦ d.snd) ?_ ?_ ?_
  · intro d hd
    rw [mem_neighborFinset, ← (Finset.mem_filter.mp hd).2]; exact d.adj
  · intro d₁ hd₁ d₂ hd₂ hsnd
    exact dart_ext ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) hsnd
  · intro u hu
    exact ⟨⟨(w, u), (mem_neighborFinset H w u).mp hu⟩, by simp, rfl⟩

private lemma card_darts_pred {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [Fintype H.Dart]
    (P : W → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun d : H.Dart ↦ P d.fst)).card =
      ∑ w ∈ Finset.univ.filter P, H.degree w := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun d : H.Dart ↦ d.fst)
    (s := Finset.univ.filter (fun d : H.Dart ↦ P d.fst))
    (t := Finset.univ.filter P)
    (fun d hd ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, hd.2⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [← card_darts_fst_eq H w]
  congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hw, h⟩⟩

private lemma card_orig_darts [Finite V] (hD : G.IsGeneralPositionDrawing ν)
    [Fintype (arrangementGraph G ν).Dart]
    [DecidablePred (fun d : (arrangementGraph G ν).Dart ↦ d.fst.val ∉ crossingPointSet G ν)] :
    (Finset.univ.filter (fun d : (arrangementGraph G ν).Dart ↦
      d.fst.val ∉ crossingPointSet G ν)).card = 2 * G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Finite (arrangementVertexSet G ν) := (finite_arrangementVertexSet hD).to_subtype
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  rw [show (Finset.univ.filter (fun d : (arrangementGraph G ν).Dart ↦
      d.fst.val ∉ crossingPointSet G ν)).card = _ by
    convert card_darts_pred (arrangementGraph G ν) (fun w ↦ w.val ∉ crossingPointSet G ν)]
  rw [show ∑ w ∈ Finset.univ.filter (fun w : arrangementVertexSet G ν ↦
      w.val ∉ crossingPointSet G ν), (arrangementGraph G ν).degree w = ∑ v : V, G.degree v from by
    refine Finset.sum_bij (fun w hw ↦
      ((mem_arrangementVertexSet_iff.mp w.property).resolve_right
          (Finset.mem_filter.mp hw).2).choose)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (mem_arrangementVertexSet_iff.mp w₁.property).resolve_right
          (Finset.mem_filter.mp hw₁).2
      have h2 := (mem_arrangementVertexSet_iff.mp w₂.property).resolve_right
          (Finset.mem_filter.mp hw₂).2
      exact Subtype.ext (by rw [← h1.choose_spec, ← h2.choose_spec]; exact congrArg _ heq)
    · intro v _
      let w : arrangementVertexSet G ν :=
        ⟨planarToComplex (ν v), planarToComplex_mem_arrangementVertexSet G ν v⟩
      have hw : w ∈ Finset.univ.filter (fun w : arrangementVertexSet G ν ↦
          w.val ∉ crossingPointSet G ν) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Set.disjoint_left.mp (disjoint_range_crossingPointSet hD) ⟨v, rfl⟩⟩
      refine ⟨w, hw, hD.injective_vertex (planarToComplex_injective
        ((mem_arrangementVertexSet_iff.mp w.property).resolve_right
          (Finset.mem_filter.mp hw).2).choose_spec)⟩
    · intro w hw
      have h1 := (mem_arrangementVertexSet_iff.mp w.property).resolve_right
          (Finset.mem_filter.mp hw).2
      have hweq : w = ⟨planarToComplex (ν h1.choose),
          planarToComplex_mem_arrangementVertexSet G ν h1.choose⟩ := Subtype.ext h1.choose_spec.symm
      conv_lhs => rw [hweq]
      exact arrangementGraph_degree_original hD h1.choose]
  rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]

private lemma card_cross_darts [Finite V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Fintype (arrangementGraph G ν).Dart]
    [DecidablePred (fun d : (arrangementGraph G ν).Dart ↦ d.fst.val ∈ crossingPointSet G ν)] :
    (Finset.univ.filter (fun d : (arrangementGraph G ν).Dart ↦
      d.fst.val ∈ crossingPointSet G ν)).card = 4 * (crossingPointSet G ν).ncard := by
  classical
  have : Finite (arrangementVertexSet G ν) := (finite_arrangementVertexSet hD).to_subtype
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  rw [show (Finset.univ.filter (fun d : (arrangementGraph G ν).Dart ↦
      d.fst.val ∈ crossingPointSet G ν)).card = _ by
    convert card_darts_pred (arrangementGraph G ν) (fun w ↦ w.val ∈ crossingPointSet G ν)]
  rw [Finset.sum_congr rfl fun w hw ↦
      arrangementGraph_degree_crossing hD hno3 w (Finset.mem_filter.mp hw).2,
    Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hbij : Set.BijOn (Subtype.val : arrangementVertexSet G ν → ℂ)
      (↑(Finset.univ.filter (fun w : arrangementVertexSet G ν ↦
        w.val ∈ crossingPointSet G ν)) : Set (arrangementVertexSet G ν))
      (crossingPointSet G ν) :=
    ⟨fun _ hw ↦ by simpa using hw, Subtype.val_injective.injOn,
      fun z hz ↦ ⟨⟨z, mem_arrangementVertexSet_iff.mpr (Or.inr hz)⟩, by simpa using hz, rfl⟩⟩
  rw [← Set.ncard_coe_finset, ← hbij.injOn.ncard_image, hbij.image_eq]

/-! ### 4. Tunnel Discharging and Non-Negativity of Total Charge -/

private noncomputable def orbitOrigDarts [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) :
    Finset (arrangementGraph G ν).Dart :=
  @Finset.filter _ (fun d : (arrangementGraph G ν).Dart ↦
    d.fst.val ∉ crossingPointSet G ν) (Classical.decPred _) (orbitDarts R O)

private lemma mem_orbitOrigDarts_iff [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) {O : FaceOrbit R}
    {d : (arrangementGraph G ν).Dart} :
    d ∈ orbitOrigDarts R O ↔ d ∈ orbitDarts R O ∧ d.fst.val ∉ crossingPointSet G ν := by
  simp [orbitOrigDarts]

private noncomputable def orbitVCount [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) : ℕ :=
  (orbitOrigDarts R O).card

private noncomputable def orbitCCount [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) : ℕ :=
  (@Finset.filter _ (fun d : (arrangementGraph G ν).Dart ↦
    d.fst.val ∈ crossingPointSet G ν) (Classical.decPred _) (orbitDarts R O)).card

private noncomputable def orbitCharge [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) : ℤ :=
  9 * (orbitVCount R O : ℤ) + 5 * (orbitCCount R O : ℤ) - 20

private def IsOneVtxTri [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) : Prop :=
  orbitVCount R O = 1 ∧ orbitCCount R O = 2

private def IsZeroQuad [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) : Prop :=
  orbitVCount R O = 0 ∧ orbitCCount R O = 4

private def IsTerminal [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) : Prop :=
  4 ≤ orbitVCount R O + orbitCCount R O ∧ ¬ IsZeroQuad R O

private def tunnelStep {W : Type u} {H : SimpleGraph W} (R : H.RotationScheme) (d : H.Dart) :
    H.Dart :=
  (R.facePerm (R.facePerm d)).symm

private lemma tunnelStep_injective {W : Type u} {H : SimpleGraph W} (R : H.RotationScheme) :
    Function.Injective (tunnelStep R) := fun d₁ d₂ h ↦ by
  unfold tunnelStep at h
  have h1 : R.facePerm (R.facePerm d₁) = R.facePerm (R.facePerm d₂) := by
    simpa using congrArg Dart.symm h
  exact R.facePerm.injective (R.facePerm.injective h1)

private def IsTunnelDart (R : (arrangementGraph G ν).RotationScheme)
    (v u₁ u₂ : ℂ) (d : (arrangementGraph G ν).Dart) : Prop :=
  (u₂ * starRingEnd ℂ u₁).im ≠ 0 ∧
    d.fst.val ∈ crossingPointSet G ν ∧ d.snd.val ∈ crossingPointSet G ν ∧
    (∃ t₁ : ℝ, 0 < t₁ ∧ d.snd.val = v + (t₁ : ℂ) * u₁) ∧
    (∃ t₂ : ℝ, 0 < t₂ ∧ d.fst.val = v + (t₂ : ℂ) * u₂) ∧
    (∃ s₁ : ℝ, (∀ t₁ : ℝ, d.snd.val = v + (t₁ : ℂ) * u₁ → t₁ < s₁) ∧
      (R.facePerm d).snd.val = v + (s₁ : ℂ) * u₁) ∧
    (∃ s₂ : ℝ, (∀ t₂ : ℝ, d.fst.val = v + (t₂ : ℂ) * u₂ → t₂ < s₂) ∧
      (R.facePerm⁻¹ d).fst.val = v + (s₂ : ℂ) * u₂)

private lemma orbitVCount_add_orbitCCount [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) :
    orbitVCount R O + orbitCCount R O = (orbitDarts R O).card := by
  classical
  rw [orbitVCount, orbitOrigDarts, orbitCCount, add_comm]
  convert Finset.card_filter_add_card_filter_not (s := orbitDarts R O)
    (fun d : (arrangementGraph G ν).Dart ↦ d.fst.val ∈ crossingPointSet G ν)

private lemma not_zero_vCount_three_cCount [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Fintype (arrangementGraph G ν).Dart] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (R : (arrangementGraph G ν).RotationScheme) (O : FaceOrbit R) :
    ¬ (orbitVCount R O = 0 ∧ orbitCCount R O = 3) := by
  classical
  have : Finite (arrangementVertexSet G ν) := (finite_arrangementVertexSet hD).to_subtype
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  rintro ⟨hv0, hc3⟩
  have hcard : (orbitDarts R O).card = 3 := by
    rw [← orbitVCount_add_orbitCCount R O, hv0, hc3]
  obtain ⟨d₁, hd₁_eq⟩ := Quotient.exists_rep O
  have hd₁ : d₁ ∈ orbitDarts R O := (mem_orbitDarts_iff R).mpr hd₁_eq
  obtain ⟨hd3, _⟩ := orbitDarts_card_eq_three_props R
    (arrangementGraph_two_le_degree hD hno3 hdeg) hd₁ hcard
  set d₂ := R.facePerm d₁; set d₃ := R.facePerm d₂
  have hd₂ := mem_orbitDarts_facePerm R hd₁
  have hd₃ := mem_orbitDarts_facePerm R hd₂
  have hall : ∀ d ∈ orbitDarts R O, d.fst.val ∈ crossingPointSet G ν := by
    intro d hd; by_contra hnot
    have hpos : 0 < orbitVCount R O :=
      Finset.card_pos.mpr ⟨d, (mem_orbitOrigDarts_iff R).mpr ⟨hd, hnot⟩⟩
    omega
  have h31 : d₃.snd = d₁.fst := by
    have := congrArg (fun e : (arrangementGraph G ν).Dart ↦ e.fst) hd3
    rwa [R.fst_facePerm] at this
  exact not_arrangementGraph_crossing_triangle hD hno3
    ⟨d₁.fst, d₂.fst, d₃.fst, hall d₁ hd₁, hall d₂ hd₂, hall d₃ hd₃,
      R.fst_facePerm d₁ ▸ d₁.adj, R.fst_facePerm d₂ ▸ d₂.adj, h31 ▸ d₃.adj⟩

private lemma exists_start_tunnelDart_of_isOneVtxTri [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Finite (arrangementVertexSet G ν)] [Fintype (arrangementGraph G ν).Dart]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hP : (arrangementGraph G ν).IsStraightLinePlanarDrawing Subtype.val)
    {O : FaceOrbit (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP)}
    (hO : IsOneVtxTri (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP) O) :
    ∃ d₀ : (arrangementGraph G ν).Dart,
      Quotient.mk _ d₀.symm = O ∧
      ∃ v u₁ u₂ : ℂ,
        IsTunnelDart (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP) v u₁ u₂ d₀ := by
  classical
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
  have hfin : Finite (arrangementVertexSet G ν) := inferInstance
  have hdegH := arrangementGraph_two_le_degree hD hno3 hdeg
  have hcard : (orbitDarts R O).card = 3 := by
    rw [← orbitVCount_add_orbitCCount R O, hO.1, hO.2]
  have h1 : (orbitOrigDarts R O).card = 1 := hO.1
  obtain ⟨e₁, he₁_filt⟩ := Finset.card_pos.mp (by omega : 0 < (orbitOrigDarts R O).card)
  obtain ⟨he₁, _⟩ := (mem_orbitOrigDarts_iff R).mp he₁_filt
  obtain ⟨he₃_fp, _⟩ := orbitDarts_card_eq_three_props R hdegH he₁ hcard
  set e₂ := R.facePerm e₁; set e₃ := R.facePerm e₂
  have he₂ := mem_orbitDarts_facePerm R he₁
  have he₃ := mem_orbitDarts_facePerm R he₂
  have hcross_of_ne : ∀ d ∈ orbitDarts R O, d ≠ e₁ → d.fst.val ∈ crossingPointSet G ν := by
    intro d hd hne; by_contra hnot
    have hsub : ({e₁, d} : Finset (arrangementGraph G ν).Dart) ⊆ orbitOrigDarts R O := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact he₁_filt
      · exact (mem_orbitOrigDarts_iff R).mpr ⟨hd, hnot⟩
    have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne.symm] at hle; omega
  have hx₁ : e₂.fst.val ∈ crossingPointSet G ν := hcross_of_ne e₂ he₂ (facePerm_ne_self R e₁)
  have hx₂ : e₃.fst.val ∈ crossingPointSet G ν :=
      hcross_of_ne e₃ he₃ (facePerm_sq_ne_self R hdegH e₁)
  let d₀ : (arrangementGraph G ν).Dart := e₂.symm
  have hd₀_symm : Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d₀.symm = O :=
    (mem_orbitDarts_iff R).mp he₂
  have hd₀_fst_eq : d₀.fst = e₃.fst := (R.fst_facePerm e₂).symm
  have he₁_symm_fst : e₁.symm.fst = e₂.fst := (R.fst_facePerm e₁).symm
  have he₃_snd : e₃.snd = e₁.fst := by
    have := congrArg (fun e : (arrangementGraph G ν).Dart ↦ e.fst) he₃_fp
    rwa [R.fst_facePerm] at this
  have hcr₁ := crossing_rot_sq hD hno3 hfin hP e₁.symm (by rwa [he₁_symm_fst])
  have hrot_e₁ : R.rot e₁.symm = e₂ := (R.facePerm_apply e₁).symm
  have hfp_d₀ : R.facePerm d₀ = R.rot (R.rot e₁.symm) := by rw [R.facePerm_apply, hrot_e₁]; rfl
  let v : ℂ := e₁.fst.val; let u₁ : ℂ := d₀.snd.val - v; let u₂ : ℂ := d₀.fst.val - v
  have him_neg : 0 < -((u₂ * starRingEnd ℂ u₁).im) := by
    have h2 := hcr₁.2; rw [hrot_e₁, he₁_symm_fst] at h2
    change 0 < ((d₀.fst.val - d₀.snd.val) * starRingEnd ℂ (v - d₀.snd.val)).im at h2
    rwa [← im_sub_mul_conj_sub_eq_neg]
  have him_ne : (u₂ * starRingEnd ℂ u₁).im ≠ 0 := by linarith
  obtain ⟨hu₁_ne, hu₂_ne⟩ := ne_zero_of_im_mul_conj_ne_zero him_ne
  have hseg₁ : d₀.snd.val ∈ openSegment ℝ v (R.facePerm d₀).snd.val := by
    have h1 := hcr₁.1; rw [← hfp_d₀, he₁_symm_fst] at h1; exact h1
  obtain ⟨s₁, hs₁_gt, hs₁_eq⟩ := ray_advance_of_mem_openSegment (v := v) (u := u₁) (t := 0) (s := 1)
    (by simp) (by simp [u₁]) zero_lt_one hseg₁
  have hcr₂ := crossing_rot_sq hD hno3 hfin hP (R.rot⁻¹ d₀) (by
    rw [fst_rot_inv, hd₀_fst_eq]; exact hx₂)
  have hrot_inv2 : R.rot (R.rot (R.rot⁻¹ d₀)) = e₃ := by
    rw [perm_apply_inv]; exact (R.facePerm_apply e₂).symm
  have hseg₂ : d₀.fst.val ∈ openSegment ℝ v (R.facePerm⁻¹ d₀).fst.val := by
    have h2 := hcr₂.1
    rw [fst_rot_inv, hrot_inv2, he₃_snd, ← fst_facePerm_inv R d₀] at h2
    exact openSegment_symm ℝ (R.facePerm⁻¹ d₀).fst.val v ▸ h2
  obtain ⟨s₂, hs₂_gt, hs₂_eq⟩ := ray_advance_of_mem_openSegment (v := v) (u := u₂) (t := 0) (s := 1)
    (by simp) (by simp [u₂]) zero_lt_one hseg₂
  refine ⟨d₀, hd₀_symm, v, u₁, u₂, him_ne, hd₀_fst_eq.symm ▸ hx₂, hx₁,
    ⟨1, one_pos, by simp [u₁]⟩, ⟨1, one_pos, by simp [u₂]⟩,
    ⟨s₁, fun t₁ ht₁ ↦ ?_, hs₁_eq⟩, ⟨s₂, fun t₂ ht₂ ↦ ?_, hs₂_eq⟩⟩
  · linarith [ray_param_unique (t₂ := 1) hu₁_ne (ht₁.symm.trans (by simp [u₁]))]
  · linarith [ray_param_unique (t₂ := 1) hu₂_ne (ht₂.symm.trans (by simp [u₂]))]

private lemma four_le_card_of_isTunnelDart [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Fintype (arrangementGraph G ν).Dart] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (R : (arrangementGraph G ν).RotationScheme) {v u₁ u₂ : ℂ} {d : (arrangementGraph G ν).Dart}
    (ht : IsTunnelDart R v u₁ u₂ d) :
    4 ≤ (orbitDarts R (Quotient.mk _ d)).card := by
  classical
  have : Finite (arrangementVertexSet G ν) := (finite_arrangementVertexSet hD).to_subtype
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  have hdegH := arrangementGraph_two_le_degree hD hno3 hdeg
  have h3 : 3 ≤ (orbitDarts R (Quotient.mk _ d)).card :=
    three_le_card_orbitDarts R hdegH (Quotient.mk _ d)
  by_contra hlt
  have hcard : (orbitDarts R (Quotient.mk _ d)).card = 3 := by omega
  obtain ⟨_, hinv⟩ := orbitDarts_card_eq_three_props R hdegH (d := d)
    ((mem_orbitDarts_iff R).mpr rfl) hcard
  have heq : (R.facePerm d).snd.val = (R.facePerm⁻¹ d).fst.val := by
    have hfst := congrArg (fun e : (arrangementGraph G ν).Dart ↦ e.fst.val) hinv
    rwa [R.fst_facePerm] at hfst
  obtain ⟨him, _, _, _, ⟨t₂, ht₂, hpt₂⟩, ⟨s₁, _, hps₁⟩, ⟨s₂, hs₂, hps₂⟩⟩ := ht
  exact ray_disjoint_of_im_mul_conj_ne_zero him (lt_trans ht₂ (hs₂ t₂ hpt₂))
    (hps₁.symm.trans (heq.trans hps₂))

private lemma isTunnelDart_tunnelStep_and_lt [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Finite (arrangementVertexSet G ν)] [Fintype (arrangementGraph G ν).Dart]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hP : (arrangementGraph G ν).IsStraightLinePlanarDrawing Subtype.val)
    {v u₁ u₂ : ℂ} {d : (arrangementGraph G ν).Dart}
    (ht : IsTunnelDart (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP) v u₁ u₂ d)
    (hquad : IsZeroQuad (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP)
      (Quotient.mk _ d)) :
    let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
    IsTunnelDart R v u₁ u₂ (tunnelStep R d) ∧
      rayParam v u₁ d.snd.val < rayParam v u₁ (tunnelStep R d).snd.val := by
  classical
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
  have hfin : Finite (arrangementVertexSet G ν) := inferInstance
  have hdegH := arrangementGraph_two_le_degree hD hno3 hdeg
  have hcard : (orbitDarts R (Quotient.mk _ d)).card = 4 := by
    rw [← orbitVCount_add_orbitCCount R, hquad.1, hquad.2]
  obtain ⟨hfp3, hd2_mem, hd3_mem⟩ := orbitDarts_card_eq_four_props R hdegH
    ((mem_orbitDarts_iff R).mpr rfl) hcard
  have hall : ∀ e ∈ orbitDarts R (Quotient.mk _ d), e.fst.val ∈ crossingPointSet G ν := by
    intro e he; by_contra hnot
    have hpos : 0 < orbitVCount R (Quotient.mk _ d) :=
      Finset.card_pos.mpr ⟨e, (mem_orbitOrigDarts_iff R).mpr ⟨he, hnot⟩⟩
    have h0 : orbitVCount R (Quotient.mk _ d) = 0 := hquad.1
    omega
  set d₁ := R.facePerm d; set d₂ := R.facePerm d₁; set d₃ := R.facePerm⁻¹ d
  set d' := tunnelStep R d
  have hd'_fst : d'.fst = d₃.fst := by
    change d₂.snd = d₃.fst
    have := congrArg (fun e : (arrangementGraph G ν).Dart ↦ e.fst) hfp3
    rwa [R.fst_facePerm] at this
  have hd'_snd : d'.snd = d₁.snd := R.fst_facePerm d₁
  have hd'_fst_cross : d'.fst.val ∈ crossingPointSet G ν := hd'_fst ▸ hall d₃ hd3_mem
  have hd'_snd_cross : d'.snd.val ∈ crossingPointSet G ν := hall d₂ hd2_mem
  obtain ⟨him, _, _, ⟨t₁, ht₁, hpt₁⟩, ⟨t₂, ht₂, hpt₂⟩, ⟨s₁, hs₁, hps₁⟩, ⟨s₂, hs₂, hps₂⟩⟩ := ht
  obtain ⟨hu₁_ne, hu₂_ne⟩ := ne_zero_of_im_mul_conj_ne_zero him
  have ht₁s₁ : t₁ < s₁ := hs₁ t₁ hpt₁
  have ht₂s₂ : t₂ < s₂ := hs₂ t₂ hpt₂
  have hcr₁ := crossing_rot_sq hD hno3 hfin hP d₁.symm (by
    change d₁.snd.val ∈ crossingPointSet G ν; rwa [← hd'_snd])
  have hfp_d' : R.facePerm d' = R.rot (R.rot d₁.symm) := by
    rw [R.facePerm_apply, show d'.symm = d₂ by simp [d', tunnelStep, d₂, d₁]]
    exact congrArg R.rot (R.facePerm_apply d₁)
  have hseg₁ : d'.snd.val ∈ openSegment ℝ d.snd.val (R.facePerm d').snd.val := by
    have h1 := hcr₁.1; rw [← hfp_d'] at h1
    have hf1 : d₁.symm.fst = d'.snd := hd'_snd.symm
    have hs1 : d₁.symm.snd = d.snd := R.fst_facePerm d
    rwa [hf1, hs1] at h1
  obtain ⟨s₁', hs₁'_gt, hs₁'_eq⟩ := ray_advance_of_mem_openSegment hpt₁
    (hd'_snd.symm ▸ hps₁) ht₁s₁ hseg₁
  have hcr₂ := crossing_rot_sq hD hno3 hfin hP (R.rot⁻¹ d') (by
    rw [fst_rot_inv]; exact hd'_fst_cross)
  have hrot_inv2 : R.rot (R.rot (R.rot⁻¹ d')) = d₃ := by
    rw [perm_apply_inv, show R.rot d' = R.facePerm d₂ from (R.facePerm_apply d₂).symm]; exact hfp3
  have hd₃_snd : d₃.snd = d.fst := by
    have := congrArg (fun e : (arrangementGraph G ν).Dart ↦ e.fst) (perm_apply_inv R.facePerm d)
    rwa [R.fst_facePerm] at this
  have hseg₂ : d'.fst.val ∈ openSegment ℝ d.fst.val (R.facePerm⁻¹ d').fst.val := by
    have h2 := hcr₂.1
    rw [fst_rot_inv, hrot_inv2, hd₃_snd, ← fst_facePerm_inv R d'] at h2
    exact openSegment_symm ℝ (R.facePerm⁻¹ d').fst.val d.fst.val ▸ h2
  obtain ⟨s₂', hs₂'_gt, hs₂'_eq⟩ := ray_advance_of_mem_openSegment hpt₂
    (hd'_fst.symm ▸ hps₂) ht₂s₂ hseg₂
  refine ⟨⟨him, hd'_fst_cross, hd'_snd_cross,
    ⟨s₁, lt_trans ht₁ ht₁s₁, hd'_snd.symm ▸ hps₁⟩,
    ⟨s₂, lt_trans ht₂ ht₂s₂, hd'_fst.symm ▸ hps₂⟩,
    ⟨s₁', fun t₁' ht₁' ↦ ?_, hs₁'_eq⟩,
    ⟨s₂', fun t₂' ht₂' ↦ ?_, hs₂'_eq⟩⟩, ?_⟩
  · linarith [ray_param_unique hu₁_ne (ht₁'.symm.trans (hd'_snd.symm ▸ hps₁))]
  · linarith [ray_param_unique hu₂_ne (ht₂'.symm.trans (hd'_fst.symm ▸ hps₂))]
  · rw [hpt₁, hd'_snd, hps₁, rayParam_apply hu₁_ne t₁, rayParam_apply hu₁_ne s₁]; exact ht₁s₁

private lemma exists_terminal_of_isTunnelDart [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Finite (arrangementVertexSet G ν)] [Fintype (arrangementGraph G ν).Dart]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hP : (arrangementGraph G ν).IsStraightLinePlanarDrawing Subtype.val)
    {v u₁ u₂ : ℂ} {d₀ : (arrangementGraph G ν).Dart}
    (ht₀ : IsTunnelDart (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP) v u₁ u₂ d₀) :
    let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
    ∃ k : ℕ,
      (∀ j < k, IsZeroQuad R (Quotient.mk _ ((tunnelStep R)^[j] d₀))) ∧
      IsTerminal R (Quotient.mk _ ((tunnelStep R)^[k] d₀)) ∧
      ((tunnelStep R)^[k] d₀).fst.val ∈ crossingPointSet G ν := by
  classical
  let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
  have hex : ∃ k : ℕ, ¬ IsZeroQuad R (Quotient.mk _ ((tunnelStep R)^[k] d₀)) := by
    by_contra hall; push Not at hall
    have ht_all : ∀ k : ℕ, IsTunnelDart R v u₁ u₂ ((tunnelStep R)^[k] d₀) := by
      intro k; induction k with
      | zero => simpa using ht₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (isTunnelDart_tunnelStep_and_lt hD hno3 hdeg hP ih (hall n)).1
    have hmono : StrictMono (fun k : ℕ ↦ rayParam v u₁ ((tunnelStep R)^[k] d₀).snd.val) :=
      strictMono_nat_of_lt_succ fun k ↦ by
        rw [Function.iterate_succ_apply']
        exact (isTunnelDart_tunnelStep_and_lt hD hno3 hdeg hP (ht_all k) (hall k)).2
    exact not_injective_infinite_finite (fun k : ℕ ↦ (tunnelStep R)^[k] d₀) fun a b hab ↦
      hmono.injective (congrArg (fun d : (arrangementGraph G ν).Dart ↦ rayParam v u₁ d.snd.val) hab)
  let k := Nat.find hex
  have hk_not := Nat.find_spec hex
  have hk_prev : ∀ j < k, IsZeroQuad R (Quotient.mk _ ((tunnelStep R)^[j] d₀)) :=
    fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  have ht_le : ∀ j ≤ k, IsTunnelDart R v u₁ u₂ ((tunnelStep R)^[j] d₀) := by
    intro j; induction j with
    | zero => intro _; simpa using ht₀
    | succ n ih =>
      intro hle; rw [Function.iterate_succ_apply']
      exact (isTunnelDart_tunnelStep_and_lt hD hno3 hdeg hP
        (ih (Nat.le_of_succ_le hle)) (hk_prev n hle)).1
  have htk := ht_le k le_rfl
  have h4 := four_le_card_of_isTunnelDart hD hno3 hdeg R htk
  rw [← orbitVCount_add_orbitCCount R] at h4
  exact ⟨k, hk_prev, ⟨h4, hk_not⟩, htk.2.1⟩

private lemma tunnel_endpoint_injective [Fintype (arrangementGraph G ν).Dart]
    (R : (arrangementGraph G ν).RotationScheme)
    {O₁ O₂ : FaceOrbit R} {d₁ d₂ : (arrangementGraph G ν).Dart}
    (hO₁ : IsOneVtxTri R O₁) (hO₂ : IsOneVtxTri R O₂)
    (hd₁ : Quotient.mk _ d₁.symm = O₁) (hd₂ : Quotient.mk _ d₂.symm = O₂)
    {k₁ k₂ : ℕ}
    (hq₁ : ∀ j < k₁, IsZeroQuad R (Quotient.mk _ ((tunnelStep R)^[j] d₁)))
    (hq₂ : ∀ j < k₂, IsZeroQuad R (Quotient.mk _ ((tunnelStep R)^[j] d₂)))
    (heq : (tunnelStep R)^[k₁] d₁ = (tunnelStep R)^[k₂] d₂) : O₁ = O₂ := by
  have hcontra : ∀ {O : FaceOrbit R} {d a : (arrangementGraph G ν).Dart},
      IsOneVtxTri R O → Quotient.mk _ d.symm = O →
      IsZeroQuad R (Quotient.mk _ a) → d = tunnelStep R a → False := by
    intro O d a hO hd hq he
    have hsymm : d.symm = R.facePerm (R.facePerm a) := by
      simpa [tunnelStep] using congrArg Dart.symm he
    have hOeq : O = Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) a := by
      rw [← hd, hsymm, quotient_mk_facePerm, quotient_mk_facePerm]
    rw [← hOeq] at hq
    have h1 := hO.1; have h2 := hq.1; omega
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => simp only [Function.iterate_zero, id_eq] at heq; rw [← hd₁, ← hd₂, heq]
    | succ m₂ =>
      simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at heq
      exact absurd (hcontra hO₁ hd₁ (hq₂ m₂ (Nat.lt_succ_self m₂)) heq) id
  | succ m₁ ih =>
    cases k₂ with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at heq
      exact absurd (hcontra hO₂ hd₂ (hq₁ m₁ (Nat.lt_succ_self m₁)) heq.symm) id
    | succ m₂ =>
      simp only [Function.iterate_succ_apply'] at heq
      exact ih (fun j hj ↦ hq₁ j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hq₂ j (Nat.lt_succ_of_lt hj)) (tunnelStep_injective R heq)

private lemma zero_le_sum_orbitCharge [Fintype V] (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [Finite (arrangementVertexSet G ν)] [Fintype (arrangementGraph G ν).Dart]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hP : (arrangementGraph G ν).IsStraightLinePlanarDrawing Subtype.val)
    [Fintype (FaceOrbit (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP))] :
    0 ≤ ∑ O : FaceOrbit (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP),
      orbitCharge (geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP) O := by
  classical
  let _ : Fintype (arrangementVertexSet G ν) := Fintype.ofFinite _
  let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
  have hdegH := arrangementGraph_two_le_degree hD hno3 hdeg
  let S_tri : Finset (FaceOrbit R) := Finset.univ.filter (IsOneVtxTri R)
  let S_term : Finset (FaceOrbit R) := Finset.univ.filter (IsTerminal R)
  let D_term : Finset (arrangementGraph G ν).Dart :=
    Finset.univ.filter (fun d ↦ IsTerminal R (Quotient.mk _ d) ∧ d.fst.val ∈ crossingPointSet G ν)
  have hex_tunnel : ∀ O : FaceOrbit R, IsOneVtxTri R O →
      ∃ d₀ : (arrangementGraph G ν).Dart, ∃ k : ℕ,
        Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d₀.symm = O ∧
        (∀ j < k, IsZeroQuad R (Quotient.mk _ ((tunnelStep R)^[j] d₀))) ∧
        IsTerminal R (Quotient.mk _ ((tunnelStep R)^[k] d₀)) ∧
        ((tunnelStep R)^[k] d₀).fst.val ∈ crossingPointSet G ν := fun O hO ↦ by
    obtain ⟨d₀, hd₀, _, _, _, ht₀⟩ := exists_start_tunnelDart_of_isOneVtxTri hD hno3 hdeg hP hO
    obtain ⟨k, hprev, hterm, hcross⟩ := exists_terminal_of_isTunnelDart hD hno3 hdeg hP ht₀
    exact ⟨d₀, k, hd₀, hprev, hterm, hcross⟩
  let φ : FaceOrbit R → (arrangementGraph G ν).Dart := fun O ↦
    if h : IsOneVtxTri R O then
      (tunnelStep R)^[(hex_tunnel O h).choose_spec.choose] (hex_tunnel O h).choose
    else Classical.choice (by obtain ⟨d, _⟩ := Quotient.exists_rep O; exact ⟨d⟩)
  have hcard_le : S_tri.card ≤ D_term.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro O hO
      have hO' : IsOneVtxTri R O := (Finset.mem_filter.mp (Finset.mem_coe.mp hO)).2
      have hspec := (hex_tunnel O hO').choose_spec.choose_spec
      rw [Finset.mem_coe]
      simp only [D_term, Finset.mem_filter, Finset.mem_univ, true_and, φ, hO', ↓reduceDIte]
      exact ⟨hspec.2.2.1, hspec.2.2.2⟩
    · intro O₁ hO₁ O₂ hO₂ heq
      have hO₁' : IsOneVtxTri R O₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hO₁)).2
      have hO₂' : IsOneVtxTri R O₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hO₂)).2
      simp only [φ, hO₁', hO₂', ↓reduceDIte] at heq
      have hs₁ := (hex_tunnel O₁ hO₁').choose_spec.choose_spec
      have hs₂ := (hex_tunnel O₂ hO₂').choose_spec.choose_spec
      exact tunnel_endpoint_injective R hO₁' hO₂' hs₁.1 hs₂.1 hs₁.2.1 hs₂.2.1 heq
  have hD_term_eq : D_term.card = ∑ O ∈ S_term, orbitCCount R O := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun d : (arrangementGraph G ν).Dart ↦
        Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d)
      (s := D_term) (t := S_term) (fun d hd ↦ by
        rw [Finset.mem_coe] at hd ⊢
        simp only [D_term, S_term, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd.1)]
    refine Finset.sum_congr rfl fun O hO ↦ ?_
    simp only [S_term, Finset.mem_filter, Finset.mem_univ, true_and] at hO
    rw [orbitCCount]; congr 1; ext d
    simp only [D_term, orbitDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hc⟩, hq⟩ ↦ ⟨hq, hc⟩, fun ⟨hq, hc⟩ ↦ ⟨⟨hq ▸ hO, hc⟩, hq⟩⟩
  let rem : FaceOrbit R → ℤ := fun O ↦
    if IsOneVtxTri R O then orbitCharge R O + 1
    else if IsTerminal R O then orbitCharge R O - (orbitCCount R O : ℤ)
    else orbitCharge R O
  have hrem_nonneg : ∀ O : FaceOrbit R, 0 ≤ rem O := fun O ↦ by
    have h3 : 3 ≤ orbitVCount R O + orbitCCount R O := by
      rw [orbitVCount_add_orbitCCount R O]; exact three_le_card_orbitDarts R hdegH O
    have hno03 := not_zero_vCount_three_cCount hD hno3 hdeg R O
    dsimp only [rem]; split_ifs with htri hterm
    · simp only [orbitCharge, htri.1, htri.2]; norm_num
    · simp only [orbitCharge]
      rcases Nat.eq_zero_or_pos (orbitVCount R O) with hv0 | hvpos
      · have h4 := hterm.1; have hnq := hterm.2; rw [IsZeroQuad] at hnq; omega
      · have h4 := hterm.1; omega
    · simp only [orbitCharge]
      by_cases h4 : 4 ≤ orbitVCount R O + orbitCCount R O
      · have hq : IsZeroQuad R O := by by_contra hnq; exact hterm ⟨h4, hnq⟩
        rw [hq.1, hq.2]; norm_num
      · rw [IsOneVtxTri] at htri; omega
  have hdiff : ∑ O : FaceOrbit R, (orbitCharge R O - rem O) =
      (∑ O ∈ S_term, (orbitCCount R O : ℤ)) - (S_tri.card : ℤ) := by
    have hrew : ∀ O : FaceOrbit R, orbitCharge R O - rem O =
        (if IsTerminal R O then (orbitCCount R O : ℤ) else 0) -
          (if IsOneVtxTri R O then (1 : ℤ) else 0) := fun O ↦ by
      dsimp only [rem]
      by_cases htri : IsOneVtxTri R O
      · have hnt : ¬ IsTerminal R O := fun ht ↦ by
          have h1 := htri.1; have h2 := htri.2; have h4 := ht.1; omega
        simp [htri, hnt]
      · by_cases hterm : IsTerminal R O <;> simp [htri, hterm]
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_rem : 0 ≤ ∑ O : FaceOrbit R, rem O := Finset.sum_nonneg fun O _ ↦ hrem_nonneg O
  have hleZ : (S_tri.card : ℤ) ≤ ∑ O ∈ S_term, (orbitCCount R O : ℤ) := by
    exact_mod_cast hD_term_eq ▸ hcard_le
  have hsplit : ∑ O : FaceOrbit R, orbitCharge R O =
      (∑ O : FaceOrbit R, rem O) + ∑ O : FaceOrbit R, (orbitCharge R O - rem O) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma ncard_edgeSet_le_ten_mul_card_of_min_degree_two [Fintype V]
    (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    G.edgeSet.ncard ≤ 10 * Fintype.card V := by
  classical
  have hfin : Finite (arrangementVertexSet G ν) := (finite_arrangementVertexSet hD).to_subtype
  have hP := arrangementGraph_isStraightLinePlanarDrawing hD
  let R := geomCCWRotationScheme (arrangementGraph G ν) Subtype.val hP
  have hfinD : Finite (arrangementGraph G ν).Dart :=
    Finite.of_injective (fun d : (arrangementGraph G ν).Dart ↦ d.toProd)
      (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)
  let _ : Fintype (arrangementGraph G ν).Dart := Fintype.ofFinite _
  let _ : Fintype (FaceOrbit R) := Fintype.ofFinite _
  have hfib_sum : ∀ P : (arrangementGraph G ν).Dart → Prop, [DecidablePred P] →
      (Finset.univ.filter P).card =
        ∑ O : FaceOrbit R,
          (@Finset.filter _ P (Classical.decPred _) (orbitDarts R O)).card := fun P _ ↦ by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun d : (arrangementGraph G ν).Dart ↦
        Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d)
      (s := Finset.univ.filter P) (t := (Finset.univ : Finset (FaceOrbit R)))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    congr 1; ext d; simp [orbitDarts, and_comm]
  have hsumV : ∑ O : FaceOrbit R, orbitVCount R O = 2 * G.edgeSet.ncard := by
    rw [← card_orig_darts hD, hfib_sum]; rfl
  have hsumC : ∑ O : FaceOrbit R, orbitCCount R O = 4 * (crossingPointSet G ν).ncard := by
    rw [← card_cross_darts hD hno3, hfib_sum]; rfl
  have hcardO : Fintype.card (FaceOrbit R) = permOrbitCount R.facePerm := by
    rw [permOrbitCount_def, Nat.card_eq_fintype_card]
  have hsum_ch : ∑ O : FaceOrbit R, orbitCharge R O =
      18 * (G.edgeSet.ncard : ℤ) + 20 * ((crossingPointSet G ν).ncard : ℤ) -
        20 * (permOrbitCount R.facePerm : ℤ) := by
    simp only [orbitCharge, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardO]
    have hsumVZ : ∑ O : FaceOrbit R, (orbitVCount R O : ℤ) =
        2 * (G.edgeSet.ncard : ℤ) := by exact_mod_cast hsumV
    have hsumCZ : ∑ O : FaceOrbit R, (orbitCCount R O : ℤ) =
        4 * ((crossingPointSet G ν).ncard : ℤ) := by exact_mod_cast hsumC
    rw [hsumVZ, hsumCZ]; ring
  have heuler := arrangementGraph_euler_ineq hD hno3 hdeg hfin hP
  have hnonneg := zero_le_sum_orbitCharge hD hno3 hdeg hP
  rw [hsum_ch] at hnonneg
  have hleZ : (G.edgeSet.ncard : ℤ) ≤ 10 * (Fintype.card V : ℤ) := by linarith
  exact_mod_cast hleZ

end ArrangementDischarging

/-! ### 5. Min-Degree-11 Induction and Main Linear Edge Bounds -/

section LinearBound

private lemma edgesCross_induce_map {V : Type u} {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} {s : Set V} {e₁ e₂ : Sym2 s}
    (h : (G.induce s).EdgesCross (ν ∘ Subtype.val) e₁ e₂) :
    G.EdgesCross ν (e₁.map Subtype.val) (e₂.map Subtype.val) := by
  rcases h with ⟨he₁, he₂, hne, u₁, v₁, u₂, v₂, rfl, rfl, hint⟩
  exact ⟨he₁, he₂, fun h ↦ hne (Sym2.map.injective Subtype.val_injective h),
    u₁.val, v₁.val, u₂.val, v₂.val, rfl, rfl, hint⟩

private lemma ncard_edgeSet_le_induce_compl_add_degree {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard ≤ (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v := by
  classical
  let E₁ : Set (Sym2 V) := {e ∈ G.edgeSet | v ∈ e}
  let E₂ : Set (Sym2 V) := {e ∈ G.edgeSet | v ∉ e}
  have hunion : G.edgeSet = E₁ ∪ E₂ := by
    ext e; simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq]; by_cases hv : v ∈ e <;> simp [hv]
  have h1 : E₁.ncard ≤ G.degree v := by
    have hsub : E₁ ⊆ (fun w : V ↦ s(v, w)) '' G.neighborSet v := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        rcases he with ⟨heG, hve⟩
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, heG, rfl⟩
        · exact ⟨a, heG.symm, Sym2.eq_swap⟩
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))
    rwa [SimpleGraph.degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  have h2 : E₂.ncard ≤ (G.induce ({v}ᶜ : Set V)).edgeSet.ncard := by
    have hsub : E₂ ⊆ (Sym2.map Subtype.val) '' (G.induce ({v}ᶜ : Set V)).edgeSet := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        rcases he with ⟨heG, hve⟩
        exact ⟨s(⟨a, fun h ↦ hve (by rw [Set.mem_singleton_iff.mp h]; exact Sym2.mem_mk_left _ _)⟩,
          ⟨b, fun h ↦ hve (by rw [Set.mem_singleton_iff.mp h]; exact Sym2.mem_mk_right _ _)⟩),
          heG, rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have hle := Set.ncard_union_le E₁ E₂; rw [← hunion] at hle; omega

private lemma ncard_edgeSet_le_ten_mul_card_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)),
      Fintype.card V = n → G.IsGeneralPositionDrawing ν →
      (¬ ∃ e₁ e₂ e₃ : Sym2 V,
        G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃) →
      G.edgeSet.ncard ≤ 10 * n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G ν hcard hD hno3; classical
    by_cases hlow : ∃ v : V, G.degree v ≤ 10
    · obtain ⟨v, hv⟩ := hlow
      have hcard' : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
        have h1 : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - Fintype.card ({v} : Set V) :=
          Fintype.card_subtype_compl (fun w : V ↦ w ∈ ({v} : Set V))
        have h2 : Fintype.card ({v} : Set V) = 1 := by simp
        omega
      have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
      have hno3' : ¬ ∃ e₁ e₂ e₃ : Sym2 ({v}ᶜ : Set V),
          (G.induce ({v}ᶜ : Set V)).EdgesCross (ν ∘ Subtype.val) e₁ e₂ ∧
          (G.induce ({v}ᶜ : Set V)).EdgesCross (ν ∘ Subtype.val) e₁ e₃ ∧
          (G.induce ({v}ᶜ : Set V)).EdgesCross (ν ∘ Subtype.val) e₂ e₃ := by
        rintro ⟨e₁, e₂, e₃, h12, h13, h23⟩
        exact hno3 ⟨e₁.map Subtype.val, e₂.map Subtype.val, e₃.map Subtype.val,
          edgesCross_induce_map h12, edgesCross_induce_map h13, edgesCross_induce_map h23⟩
      have hind := ih (n - 1) (by omega) (G.induce ({v}ᶜ : Set V)) (ν ∘ Subtype.val)
        hcard' (hD.induce ({v}ᶜ : Set V)) hno3'
      have hstep := ncard_edgeSet_le_induce_compl_add_degree G v; omega
    · push Not at hlow
      rw [← hcard]
      exact ncard_edgeSet_le_ten_mul_card_of_min_degree_two hD hno3
        (fun v ↦ by have := hlow v; omega)

/-- A finite simple graph admitting a general-position straight-line drawing in the plane with no
three pairwise crossing edges has at most `10 * Fintype.card V` edges. -/
theorem ncard_edgeSet_le_ten_mul_card_of_no_three_edgesCross
    {V : Type u} [Fintype V] (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃) :
    G.edgeSet.ncard ≤ 10 * Fintype.card V :=
  ncard_edgeSet_le_ten_mul_card_aux (Fintype.card V) G ν rfl hD hno3

/-- Every general-position straight-line drawing of a finite simple graph on a nonempty vertex set
with at least `11 * Fintype.card V` edges contains three pairwise crossing edges. -/
theorem exists_three_pairwise_edgesCross_of_eleven_mul
    {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) (hD : G.IsGeneralPositionDrawing ν)
    (hedges : (11 : ℝ) * (Fintype.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃ := by
  by_contra hno3
  have hle := ncard_edgeSet_le_ten_mul_card_of_no_three_edgesCross G ν hD hno3
  have hleR : (G.edgeSet.ncard : ℝ) ≤ (10 : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hle
  have hpos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  linarith

end LinearBound

end SimpleGraph
