module

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDuality

import PaperLib.Combinatorics.SetFamily.SubspaceExtremal
import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannAdjacency
import Mathlib.FieldTheory.Finiteness

/-!
# Base Case and Witnesses for Degree-1 Boolean Functions on the Binary Grassmann Scheme

This module proves the $(\ell, \dim_{\mathbb{F}_2} V) = (2, 4)$ base case of the Filmus–Ihringer
(2019) classification of $\{0, 1\}$-valued functions in the degree-$1$ inclusion subspace
`GrassmannScheme.inclSubspace 2 1` over $\mathbb{F}_2$, together with explicit `[Nontrivial]`
non-vacuity and separation witnesses on $\mathbb{F}_2^4$:

- **Base case at $(\ell, \dim V) = (2, 4)$**: every Boolean function
  $f \in \mathrm{inclSubspace}\,2\,1$ on $2$-planes in a $4$-dimensional $\mathbb{F}_2$-vector
  space coincides, up to Boolean complementation $f \mapsto \mathbf{1} - f$, with $0$, a point
  indicator, a hyperplane indicator, or a disjoint point-plus-hyperplane indicator
  (`GrassmannScheme.boolean_degree_one_classification_finrank_four`).
- **Witnesses on $\mathbb{F}_2^4$**:
  `GrassmannScheme.exists_boolean_degree_one_witnesses_zmod_two_fin_four` exhibits `[Nontrivial]`
  witnesses for all four canonical degree-$1$ Boolean forms together with an explicit Boolean
  function outside `inclSubspace 2 1`.

## Main declarations

- `GrassmannScheme.boolean_degree_one_classification_finrank_four`
- `GrassmannScheme.exists_boolean_degree_one_witnesses_zmod_two_fin_four`

## References

* Yuval Filmus, Anqi Li, Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
  arXiv:2608.11320 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace GrassmannScheme

/-! ### 1. Binary projective geometry helpers and base case at `(ℓ, dim V) = (2, 4)` -/

section BaseCaseFinrankFour

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

private lemma mem_span_singleton_zmod_two {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (x y : U) : y ∈ (ZMod 2 ∙ x) ↔ y = 0 ∨ y = x := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc; exact Or.inl hc.symm
    · rw [one_smul] at hc; exact Or.inr hc.symm
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private lemma zmod_two_add_self {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] (y : U) :
    y + y = 0 := by
  rw [← one_smul (ZMod 2) y, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private lemma add_ne_zero_of_ne {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] {x y : U}
    (hxy : x ≠ y) : x + y ≠ 0 := by
  intro h
  apply hxy
  calc x = x + (y + y) := by rw [zmod_two_add_self, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

private noncomputable def lineOf {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (x : U) (hx : x ≠ 0) : Grassmannian (ZMod 2) 1 U :=
  ⟨ZMod 2 ∙ x, Module.Finite.of_finite, finrank_span_singleton hx⟩

@[simp]
private lemma lineOf_submodule {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (x : U) (hx : x ≠ 0) : (lineOf x hx).submodule = ZMod 2 ∙ x :=
  rfl

private lemma lineOf_eq_iff {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    {x y : U} (hx : x ≠ 0) (hy : y ≠ 0) : lineOf x hx = lineOf y hy ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hxmem : x ∈ (lineOf y hy).submodule := by
    rw [← h, lineOf_submodule]
    exact Submodule.mem_span_singleton_self x
  rcases (mem_span_singleton_zmod_two y x).mp hxmem with rfl | rfl
  · exact absurd rfl hx
  · rfl

private lemma exists_nonzero_rep_line {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Finite U] (L : Grassmannian (ZMod 2) 1 U) :
    ∃ (x : U) (hx : x ≠ 0), L = lineOf x hx := by
  obtain ⟨x, hxL, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
  refine ⟨x, hx0, Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
    (by rw [finrank_span_singleton hx0, L.finrank_submodule])).symm⟩

private noncomputable def planeOf {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    {x y : U} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : Grassmannian (ZMod 2) 2 U :=
  ⟨(ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y), Module.Finite.of_finite, by
    have hny : y ∉ (ZMod 2 ∙ x) := by
      rw [mem_span_singleton_zmod_two]
      rintro (rfl | rfl) <;> [exact hy rfl; exact hxy rfl]
    rw [Submodule.finrank_sup_span_singleton hny, finrank_span_singleton hx]⟩

@[simp]
private lemma planeOf_submodule {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    {x y : U} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    (planeOf hx hy hxy).submodule = (ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y) :=
  rfl

private lemma filter_lines_planeOf {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U]
    {x y : U} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    [DecidableEq (Grassmannian (ZMod 2) 1 U)]
    [DecidablePred fun L : Grassmannian (ZMod 2) 1 U ↦
      L.submodule ≤ (planeOf hx hy hxy).submodule] :
    Finset.univ.filter
        (fun L : Grassmannian (ZMod 2) 1 U ↦ L.submodule ≤ (planeOf hx hy hxy).submodule) =
      {lineOf x hx, lineOf y hy, lineOf (x + y) (add_ne_zero_of_ne hxy)} := by
  classical
  ext L
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, planeOf_submodule]
  constructor
  · intro hL
    obtain ⟨z, hz0, rfl⟩ := exists_nonzero_rep_line L
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hL (Submodule.mem_span_singleton_self z))
    rw [mem_span_singleton_zmod_two] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd (zero_add (0 : U)) hz0
    · right; left; simp
    · left; simp
    · right; right; simp
  · rintro (rfl | rfl | rfl)
    · exact le_sup_left
    · exact le_sup_right
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))))

private lemma natCast_qBinom (q n r : ℕ) :
    ((qBinom q n r : ℕ) : ℝ) = qBinom (q : ℝ) n r :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n r

private lemma qBinom_two_two_one : qBinom 2 2 1 = 3 := by decide

private lemma qBinom_two_three_one : qBinom 2 3 1 = 7 := by decide

private lemma qBinom_two_three_two : qBinom 2 3 2 = 7 := by decide

private lemma qBinom_two_four_one : qBinom 2 4 1 = 15 := by decide

private lemma qBinom_two_four_two : qBinom 2 4 2 = 35 := by decide

private lemma card_lines_in_grassmannian {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {k : ℕ} (A : Grassmannian F k V)
    [DecidablePred fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule] :
    (Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule)).card =
      qBinom (Fintype.card F) k 1 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hbij :
      (Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule)).card =
        (Finset.univ.filter (fun U : Submodule F V ↦
          U ≤ A.submodule ∧ Module.finrank F U = 1)).card := by
    refine Finset.card_bij (fun L _ ↦ L.submodule)
      (fun L hL ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2, L.finrank_submodule⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun U hU ↦ ?_)
    have h := (Finset.mem_filter.mp hU).2
    exact ⟨⟨U, Module.Finite.of_finite, h.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
  rw [hbij, Submodule.card_le_and_finrank_eq A.submodule 1, A.finrank_submodule]

private lemma card_filter_grassmannian_le_top {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] {k : ℕ} (P : Submodule (ZMod 2) U → Prop) [DecidablePred P]
    [DecidablePred fun A : Grassmannian (ZMod 2) k U ↦ P A.submodule] :
    (Finset.univ.filter (fun A : Grassmannian (ZMod 2) k U ↦ P A.submodule)).card =
      (Finset.univ.filter (fun A : Submodule (ZMod 2) U ↦
        P A ∧ Module.finrank (ZMod 2) A = k)).card := by
  classical
  rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable]
  refine Finset.card_bij (fun A _ ↦ A.submodule)
    (fun A hA ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2, A.finrank_submodule⟩)
    (fun _ _ _ _ h ↦ Grassmannian.ext h)
    (fun S hS ↦ ⟨⟨S, Module.Finite.of_finite, (Finset.mem_filter.mp hS).2.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩, rfl⟩)

private lemma card_grassmannian_le_and_finrank_eq {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] (W : Submodule (ZMod 2) U) (k : ℕ)
    [DecidablePred fun A : Grassmannian (ZMod 2) k U ↦ A.submodule ≤ W] :
    (Finset.univ.filter (fun A : Grassmannian (ZMod 2) k U ↦ A.submodule ≤ W)).card =
      qBinom 2 (Module.finrank (ZMod 2) W) k := by
  classical
  rw [card_filter_grassmannian_le_top (U := U) (k := k) (· ≤ W),
    Submodule.card_le_and_finrank_eq W k, ZMod.card 2]

private lemma card_grassmannian_two_through_line {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (hV : Module.finrank (ZMod 2) V = 4) (L : Grassmannian (ZMod 2) 1 V)
    [DecidablePred fun A : Grassmannian (ZMod 2) 2 V ↦ L.submodule ≤ A.submodule] :
    (Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦ L.submodule ≤ A.submodule)).card =
      7 := by
  classical
  rw [card_filter_grassmannian_le_top (U := V) (k := 2) (L.submodule ≤ ·)]
  have hflt : Finset.univ.filter
      (fun A : Submodule (ZMod 2) V ↦ L.submodule ≤ A ∧ Module.finrank (ZMod 2) A = 2) =
      Finset.univ.filter (fun A : Submodule (ZMod 2) V ↦ L.submodule ≤ A ∧ A ≤ ⊤ ∧
        Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) L.submodule + 1) := by
    ext A; simp [L.finrank_submodule]
  rw [hflt, Submodule.card_le_and_le_and_finrank_eq le_top 1, finrank_top, hV,
    L.finrank_submodule, ZMod.card 2, qBinom_two_three_one]

private lemma sum_bool_filter_eq_card {U : Type*} [Fintype U] (f : U → ℝ)
    (hf : ∀ a, f a = 0 ∨ f a = 1) (P : U → Prop) [DecidablePred P] :
    (∑ a ∈ Finset.univ.filter P, f a) =
      (((Finset.univ.filter (fun a ↦ f a = 1)).filter P).card : ℝ) := by
  classical
  rw [Finset.sum_filter, Finset.filter_comm]
  have h1 : ∑ a : U, (if P a then f a else 0) =
      ∑ _a ∈ Finset.univ.filter (fun a ↦ P a ∧ f a = 1), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases hf a with h | h <;> simp [h]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext a; simp

private lemma adjOp_two_finrank_four {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (hV : Module.finrank (ZMod 2) V = 4) {f : Space (ZMod 2) V 2}
    (hf_deg : f ∈ inclSubspace 2 1) :
    adjOp 2 f =
      (3 : ℝ) • f +
        (3 * (∑ A : Grassmannian (ZMod 2) 2 V, f A) / 7) •
          (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 2 V ↦ (1 : ℝ)) := by
  classical
  obtain ⟨g, hg_mem, hg_sum⟩ :=
    exists_harmonic_sum_of_mem_inclSubspace (by decide : 1 ≤ 2) hf_deg
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hg_sum
  have hg0_mem : g 0 ∈ harmonicSubspace 2 0 := hg_mem 0 (by decide)
  have hg1_mem : g 1 ∈ harmonicSubspace 2 1 := hg_mem 1 (by decide)
  obtain ⟨c, hc⟩ := mem_inclSubspace_zero_iff.mp (harmonicSubspace_le_inclSubspace 2 0 hg0_mem)
  let ones : Space (ZMod 2) V 2 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hinner_g1 : ∑ A : Grassmannian (ZMod 2) 2 V, g 1 A = 0 := by
    have h0 := (Submodule.mem_orthogonal _ _).mp hg1_mem.2 ones
      (mem_inclSubspace_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩)
    rw [inner_space_eq_sum] at h0
    simpa [ones] using h0
  have hcard35 : Fintype.card (Grassmannian (ZMod 2) 2 V) = 35 := by
    rw [card_grassmannian, ZMod.card 2, hV, qBinom_two_four_two]
  have hsum_f : ∑ A : Grassmannian (ZMod 2) 2 V, f A = 35 * c := by
    have h1 : ∑ A : Grassmannian (ZMod 2) 2 V, f A =
        ∑ A : Grassmannian (ZMod 2) 2 V, (g 0 A + g 1 A) :=
      Finset.sum_congr rfl fun A _ ↦ by rw [hg_sum, PiLp.add_apply]
    have h2 : ∑ A : Grassmannian (ZMod 2) 2 V, g 0 A = ∑ _A : Grassmannian (ZMod 2) 2 V, c :=
      Finset.sum_congr rfl fun A _ ↦ hc A
    rw [h1, Finset.sum_add_distrib, hinner_g1, add_zero, h2, Finset.sum_const, Finset.card_univ,
      hcard35, nsmul_eq_mul]
    ring
  have h0_eig : adjOp 2 (g 0) = (18 : ℝ) • g 0 := by
    rw [adjOp_eq_smul_of_mem_harmonicSubspace (by decide) hg0_mem, ZMod.card 2, hV,
      adjEigenvalue_two_four_two_eval.2.2.1]
  have h1_eig : adjOp 2 (g 1) = (3 : ℝ) • g 1 := by
    rw [adjOp_eq_smul_of_mem_harmonicSubspace (by decide) hg1_mem, ZMod.card 2, hV,
      adjEigenvalue_two_four_two_eval.2.2.2.1]
  ext A
  have hf_adj : adjOp 2 f = (18 : ℝ) • g 0 + (3 : ℝ) • g 1 := by
    rw [hg_sum, map_add, h0_eig, h1_eig]
  rw [hf_adj, hsum_f]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcA := hc A
  have hfA : f A = g 0 A + g 1 A := by rw [hg_sum, PiLp.add_apply]
  rw [hfA, hcA]
  change 18 * c + 3 * g 1 A = 3 * (c + g 1 A) + 3 * (35 * c) / 7 * 1
  ring

private lemma card_fourteen_step {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (hV : Module.finrank (ZMod 2) V = 4) {f : Space (ZMod 2) V 2}
    (hf_bool : ∀ A, f A = 0 ∨ f A = 1) (hf_deg : f ∈ inclSubspace 2 1)
    (hcard14 : (Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦ f A = 1)).card = 14) :
    ∃ (x : V) (W : Submodule (ZMod 2) V),
      Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
      x ∉ W ∧
      f = pointIndicator x 2 + hyperplaneIndicator W 2 := by
  classical
  let S : Finset (Grassmannian (ZMod 2) 2 V) := Finset.univ.filter (fun A ↦ f A = 1)
  let pN : Grassmannian (ZMod 2) 1 V → ℕ :=
    fun L ↦ (S.filter (fun A ↦ L.submodule ≤ A.submodule)).card
  have hp_eq (L : Grassmannian (ZMod 2) 1 V) : inclOp 1 2 f L = (pN L : ℝ) := by
    rw [inclOp_apply_filter, sum_bool_filter_eq_card (fun A ↦ f A) hf_bool]
  have hsum_f : ∑ A : Grassmannian (ZMod 2) 2 V, f A = 14 := by
    simpa [S, hcard14] using
      sum_bool_filter_eq_card (fun A : Grassmannian (ZMod 2) 2 V ↦ f A) hf_bool (fun _ ↦ True)
  have hcomp : inclOpAdj (F := ZMod 2) (V := V) 1 2 (inclOp 1 2 f) =
      (6 : ℝ) • f +
        (6 : ℝ) • (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 2 V ↦ (1 : ℝ)) := by
    have hfac := LinearMap.congr_fun
      (inclOpAdj_comp_inclOp_pred (F := ZMod 2) (V := V) (by decide : 1 ≤ 2)) f
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ZMod.card 2, ← natCast_qBinom, qBinom_two_two_one, adjOp_two_finrank_four hV hf_deg,
      hsum_f] at hfac
    ext A
    rw [hfac]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hplane (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
      pN (lineOf x hx) + pN (lineOf y hy) + pN (lineOf (x + y) (add_ne_zero_of_ne hxy)) =
        6 * (if f (planeOf hx hy hxy) = 1 then 1 else 0) + 6 := by
    have hev := congrArg (fun v : Space (ZMod 2) V 2 ↦ v (planeOf hx hy hxy)) hcomp
    rw [inclOpAdj_apply_filter, filter_lines_planeOf hx hy hxy] at hev
    have hne1 : lineOf x hx ≠ lineOf y hy := by rwa [ne_eq, lineOf_eq_iff]
    have hne2 : lineOf x hx ≠ lineOf (x + y) (add_ne_zero_of_ne hxy) := by
      rw [ne_eq, lineOf_eq_iff]
      intro h; apply hy
      calc y = x + (x + y) := by rw [← add_assoc, zmod_two_add_self, zero_add]
        _ = 0 := by rw [← h, zmod_two_add_self]
    have hne3 : lineOf y hy ≠ lineOf (x + y) (add_ne_zero_of_ne hxy) := by
      rw [ne_eq, lineOf_eq_iff]
      intro h; apply hx
      calc x = (x + y) + y := by rw [add_assoc, zmod_two_add_self, add_zero]
        _ = 0 := by rw [← h, zmod_two_add_self]
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton, hp_eq, hp_eq, hp_eq] at hev
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hev
    rcases hf_bool (planeOf hx hy hxy) with h0 | h1
    · simp only [h0, zero_ne_one, ↓reduceIte, mul_zero, zero_add] at hev ⊢
      have hR : ((pN (lineOf x hx) + pN (lineOf y hy) +
          pN (lineOf (x + y) (add_ne_zero_of_ne hxy)) : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    · simp only [h1, ↓reduceIte, mul_one] at hev ⊢
      have hR : ((pN (lineOf x hx) + pN (lineOf y hy) +
          pN (lineOf (x + y) (add_ne_zero_of_ne hxy)) : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
  have hmod3_ext {x y z : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
      (hz : z ∉ (planeOf hx hy hxy).submodule) :
      pN (lineOf z (fun h ↦ hz (h ▸ Submodule.zero_mem _))) % 3 =
          pN (lineOf (x + y) (add_ne_zero_of_ne hxy)) % 3 ∧
        (pN (lineOf x hx) + pN (lineOf y hy) +
          pN (lineOf z (fun h ↦ hz (h ▸ Submodule.zero_mem _)))) % 3 = 0 := by
    have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ Submodule.zero_mem _)
    have hxz : x ≠ z := fun h ↦
      hz (h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
    have hyz : y ≠ z := fun h ↦
      hz (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
    have hxz0 : x + z ≠ 0 := add_ne_zero_of_ne hxz
    have hyz0 : y + z ≠ 0 := add_ne_zero_of_ne hyz
    have hxz_yz : x + z ≠ y + z := fun h ↦ hxy (by
      calc x = (x + z) + z := by rw [add_assoc, zmod_two_add_self, add_zero]
        _ = (y + z) + z := by rw [h]
        _ = y := by rw [add_assoc, zmod_two_add_self, add_zero])
    have heq_xy : (x + z) + (y + z) = x + y := by
      calc (x + z) + (y + z) = x + y + (z + z) := by abel
        _ = x + y := by rw [zmod_two_add_self, add_zero]
    have h1 := hplane x y hx hy hxy
    have h2 := hplane x z hx hz0 hxz
    have h3 := hplane y z hy hz0 hyz
    have h4 := hplane (x + z) (y + z) hxz0 hyz0 hxz_yz
    have hp4 : pN (lineOf ((x + z) + (y + z)) (add_ne_zero_of_ne hxz_yz)) =
        pN (lineOf (x + y) (add_ne_zero_of_ne hxy)) := by
      congr 1; simp [heq_xy]
    rw [hp4] at h4
    omega
  have hmod3_const (L₁ L₂ : Grassmannian (ZMod 2) 1 V) : pN L₁ % 3 = pN L₂ % 3 := by
    obtain ⟨x, hx, rfl⟩ := exists_nonzero_rep_line L₁
    obtain ⟨y, hy, rfl⟩ := exists_nonzero_rep_line L₂
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · let P := (planeOf hx hy hxy).submodule
      have hP_not_top : ¬ (⊤ : Submodule (ZMod 2) V) ≤ P := fun htop ↦ by
        have hd := (planeOf hx hy hxy).finrank_submodule
        have := Submodule.finrank_mono htop
        rw [finrank_top, hV] at this; change Module.finrank (ZMod 2) P = 2 at hd; omega
      obtain ⟨z₁, -, hz₁P⟩ := not_le_iff_exists_mem_notMem.mp hP_not_top
      have hPz₁_not_top : ¬ (⊤ : Submodule (ZMod 2) V) ≤ P ⊔ (ZMod 2 ∙ z₁) := fun htop ↦ by
        have hd : Module.finrank (ZMod 2) ↥(P ⊔ (ZMod 2 ∙ z₁)) = 3 := by
          rw [Submodule.finrank_sup_span_singleton hz₁P, (planeOf hx hy hxy).finrank_submodule]
        have := Submodule.finrank_mono htop
        rw [finrank_top, hV] at this; omega
      obtain ⟨z₂, -, hz₂P⟩ := not_le_iff_exists_mem_notMem.mp hPz₁_not_top
      have hz₁0 : z₁ ≠ 0 := fun h ↦ hz₁P (h ▸ Submodule.zero_mem _)
      have hxz₁ : x ≠ z₁ := fun h ↦
        hz₁P (h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
      have hyz₁ : y ≠ z₁ := fun h ↦
        hz₁P (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (R := ZMod 2) y))
      have hle1 : (ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ z₁) ≤ P ⊔ (ZMod 2 ∙ z₁) :=
        sup_le (le_sup_left.trans le_sup_left) le_sup_right
      have hle2 : (ZMod 2 ∙ y) ⊔ (ZMod 2 ∙ z₁) ≤ P ⊔ (ZMod 2 ∙ z₁) :=
        sup_le (le_sup_right.trans le_sup_left) le_sup_right
      have ha := hmod3_ext hx hy hxy hz₁P
      have hb := hmod3_ext hx hy hxy (fun h ↦ hz₂P (Submodule.mem_sup_left h))
      have hc := hmod3_ext hx hz₁0 hxz₁ (fun h ↦ hz₂P (hle1 h))
      have hd := hmod3_ext hy hz₁0 hyz₁ (fun h ↦ hz₂P (hle2 h))
      omega
  have hsum_pN : ∑ L : Grassmannian (ZMod 2) 1 V, pN L = 42 := by
    have hR : ∑ L : Grassmannian (ZMod 2) 1 V, (pN L : ℝ) = 42 := by
      have h1 : ∑ L : Grassmannian (ZMod 2) 1 V, (pN L : ℝ) =
          @inner ℝ (Space (ZMod 2) V 1) _ (inclOp 1 2 f) (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
        rw [inner_space_eq_sum]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [hp_eq, PiLp.toLp_apply, mul_one]
      rw [h1, inclOp_inner_eq, inner_space_eq_sum]
      have hadj (A : Grassmannian (ZMod 2) 2 V) :
          inclOpAdj 1 2 (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 1 V ↦ (1 : ℝ)) A = 3 := by
        rw [inclOpAdj_apply_filter, Finset.sum_const, card_lines_in_grassmannian A, ZMod.card 2,
          qBinom_two_two_one]
        norm_num
      have h2 : ∑ A : Grassmannian (ZMod 2) 2 V, f A *
            inclOpAdj 1 2 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) A =
          3 * ∑ A : Grassmannian (ZMod 2) 2 V, f A := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ ↦ by rw [hadj A, mul_comm]
      rw [h2, hsum_f]; norm_num
    exact_mod_cast hR
  have hsum_pN_sq : ∑ L : Grassmannian (ZMod 2) 1 V, pN L ^ 2 = 168 := by
    have hR : ∑ L : Grassmannian (ZMod 2) 1 V, (pN L : ℝ) ^ 2 = 168 := by
      have h1 : ∑ L : Grassmannian (ZMod 2) 1 V, (pN L : ℝ) ^ 2 =
          @inner ℝ (Space (ZMod 2) V 1) _ (inclOp 1 2 f) (inclOp 1 2 f) := by
        rw [inner_space_eq_sum]
        exact Finset.sum_congr rfl fun L _ ↦ by rw [hp_eq, sq]
      rw [h1, inclOp_inner_eq, hcomp, inner_add_right, inner_smul_right, inner_smul_right,
        inner_space_eq_sum, inner_space_eq_sum]
      have hff : ∑ A : Grassmannian (ZMod 2) 2 V, f A * f A = 14 := by
        rw [← hsum_f]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rcases hf_bool A with h | h <;> simp [h]
      have hf1 : ∑ A : Grassmannian (ZMod 2) 2 V,
          f A * (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) 2 V ↦ (1 : ℝ)) A = 14 := by
        simpa using hsum_f
      rw [hff, hf1]; norm_num
    exact_mod_cast hR
  have hpN_le (L : Grassmannian (ZMod 2) 1 V) : pN L ≤ 7 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_eq
      (card_grassmannian_two_through_line hV L)
  have hcard15 : Fintype.card (Grassmannian (ZMod 2) 1 V) = 15 := by
    rw [card_grassmannian, ZMod.card 2, hV, qBinom_two_four_one]
  obtain ⟨L_any⟩ := Fintype.card_pos_iff.mp (hcard15.symm ▸ by decide :
    0 < Fintype.card (Grassmannian (ZMod 2) 1 V))
  have hc3_eq_one : pN L_any % 3 = 1 := by
    have hmod : pN L_any % 3 = 0 ∨ pN L_any % 3 = 1 ∨ pN L_any % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have h9 : 9 ∣ ∑ L : Grassmannian (ZMod 2) 1 V, pN L ^ 2 := Finset.dvd_sum fun L _ ↦ by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero ((hmod3_const L L_any).trans h0)
        exact ⟨k ^ 2, by rw [hk]; ring⟩
      rw [hsum_pN_sq] at h9; omega
    · exact h1
    · exfalso
      have hrel (L : Grassmannian (ZMod 2) 1 V) : pN L ^ 2 + 10 = 7 * pN L := by
        have : pN L % 3 = 2 := (hmod3_const L L_any).trans h2
        have := hpN_le L
        rcases (by omega : pN L = 2 ∨ pN L = 5) with h | h <;> simp [h]
      have hsum_rel := Finset.sum_congr rfl fun L (_ : L ∈ Finset.univ) ↦ hrel L
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard15, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_pN_sq, hsum_pN] at hsum_rel
      omega
  have hpN_vals (L : Grassmannian (ZMod 2) 1 V) : pN L = 1 ∨ pN L = 4 ∨ pN L = 7 := by
    have := (hmod3_const L L_any).trans hc3_eq_one; have := hpN_le L; omega
  let hfun : V → ZMod 2 := fun x ↦ if hx : x = 0 then 0 else (pN (lineOf x hx) : ZMod 2)
  let φ : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := hfun
      map_add' := fun x y ↦ by
        by_cases hx : x = 0; · subst hx; simp [hfun]
        by_cases hy : y = 0; · subst hy; simp [hfun]
        by_cases hxy : x = y
        · subst hxy; rw [zmod_two_add_self]; simp only [hfun, ↓reduceDIte, hx]
          exact (CharTwo.add_self_eq_zero _).symm
        · have hxy0 : x + y ≠ 0 := add_ne_zero_of_ne hxy
          simp only [hfun, hx, hy, hxy0, ↓reduceDIte]
          have hzmod : ((pN (lineOf x hx) + pN (lineOf y hy) +
              pN (lineOf (x + y) hxy0) : ℕ) : ZMod 2) = 0 := by
            rw [hplane x y hx hy hxy]; split_ifs <;> decide
          push_cast at hzmod
          have hz := eq_neg_of_add_eq_zero_right hzmod
          rwa [CharTwo.neg_eq] at hz
      map_smul' := fun c x ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul]; simp [hfun]
        · rw [one_smul, RingHom.id_apply, one_smul] }
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h4 (L : Grassmannian (ZMod 2) 1 V) : pN L = 4 := by
      obtain ⟨x, hx0, rfl⟩ := exists_nonzero_rep_line L
      have hmod2 : (pN (lineOf x hx0) : ZMod 2) = 0 := by
        simpa [φ, hfun, hx0] using congrFun (congrArg DFunLike.coe h0) x
      have hdvd : 2 ∣ pN (lineOf x hx0) := (ZMod.natCast_eq_zero_iff _ 2).mp hmod2
      rcases hpN_vals (lineOf x hx0) with h | h | h <;> omega
    have hsum60 : ∑ L : Grassmannian (ZMod 2) 1 V, pN L = 60 := by
      have hc : ∑ L : Grassmannian (ZMod 2) 1 V, pN L =
          ∑ _L : Grassmannian (ZMod 2) 1 V, 4 := Finset.sum_congr rfl fun L _ ↦ h4 L
      rw [hc, Finset.sum_const, Finset.card_univ, hcard15, nsmul_eq_mul]; norm_num
    omega
  let W : Submodule (ZMod 2) V := LinearMap.ker φ
  have hW_dim : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V := by
    have hrange : LinearMap.range φ = ⊤ := by
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hφ_ne
      rw [eq_top_iff]; intro c _
      have hv1 : φ v = 1 := (zmod2_eq_zero_or_one (φ v)).resolve_left hv
      exact ⟨c • v, by simp [hv1]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at hrn
    dsimp only [W]; omega
  have hpW_four {L : Grassmannian (ZMod 2) 1 V} (hLW : L.submodule ≤ W) : pN L = 4 := by
    obtain ⟨x, hx0, rfl⟩ := exists_nonzero_rep_line L
    have hmod2 : (pN (lineOf x hx0) : ZMod 2) = 0 := by
      simpa [φ, hfun, hx0] using LinearMap.mem_ker.mp (hLW (Submodule.mem_span_singleton_self x))
    have hdvd : 2 ∣ pN (lineOf x hx0) := (ZMod.natCast_eq_zero_iff _ 2).mp hmod2
    rcases hpN_vals (lineOf x hx0) with h | h | h <;> omega
  let L_in := Finset.univ.filter (fun L : Grassmannian (ZMod 2) 1 V ↦ L.submodule ≤ W)
  let L_out := Finset.univ.filter (fun L : Grassmannian (ZMod 2) 1 V ↦ ¬ L.submodule ≤ W)
  have hL_in_card : L_in.card = 7 := by
    rw [card_grassmannian_le_and_finrank_eq W 1, show Module.finrank (ZMod 2) W = 3 by omega,
      qBinom_two_three_one]
  have hL_out_card : L_out.card = 8 := by
    have hpart : L_in.card + L_out.card = 15 := by
      simpa [L_in, L_out, hcard15] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Grassmannian (ZMod 2) 1 V)))
        (p := fun L ↦ L.submodule ≤ W)
    omega
  have hsum_out : ∑ L ∈ L_out, pN L = 14 := by
    have hsp : (∑ L ∈ L_in, pN L) + ∑ L ∈ L_out, pN L = 42 := by
      simpa [L_in, L_out, hsum_pN] using
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun L ↦ L.submodule ≤ W) pN
    have hin : ∑ L ∈ L_in, pN L = 28 := by
      have hc : ∑ L ∈ L_in, pN L = ∑ _L ∈ L_in, 4 :=
        Finset.sum_congr rfl fun L hL ↦ hpW_four (Finset.mem_filter.mp hL).2
      rw [hc, Finset.sum_const, hL_in_card, nsmul_eq_mul]; norm_num
    omega
  obtain ⟨L₀, hL₀_out, hpL₀⟩ : ∃ L₀ ∈ L_out, pN L₀ = 7 := by
    by_contra! hall
    have hle1 : ∑ L ∈ L_out, pN L ≤ ∑ _L ∈ L_out, 1 := Finset.sum_le_sum fun L hL ↦ by
      obtain ⟨x, hx0, rfl⟩ := exists_nonzero_rep_line L
      have hxW : x ∉ W := fun hx ↦ (Finset.mem_filter.mp hL).2
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      have hndvd : ¬ 2 ∣ pN (lineOf x hx0) := mt (ZMod.natCast_eq_zero_iff _ 2).mpr
        (by simpa [φ, hfun, hx0] using fun h ↦ hxW (LinearMap.mem_ker.mpr h))
      rcases hpN_vals (lineOf x hx0) with h1 | h4 | h7
      · exact h1.le
      · exact absurd (h4 ▸ by decide) hndvd
      · exact absurd h7 (hall _ hL)
    rw [Finset.sum_const, hL_out_card, nsmul_eq_mul, mul_one] at hle1; omega
  obtain ⟨x₀, hx₀0, rfl⟩ := exists_nonzero_rep_line L₀
  have hx₀W : x₀ ∉ W := fun hx ↦ (Finset.mem_filter.mp hL₀_out).2
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  let S_pt := Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦ x₀ ∈ A.submodule)
  let S_hyp := Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦ A.submodule ≤ W)
  have hS_pt_sub : S_pt ⊆ S := by
    have hcard_eq : (Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦
        (lineOf x₀ hx₀0).submodule ≤ A.submodule)).card = 7 :=
      card_grassmannian_two_through_line hV (lineOf x₀ hx₀0)
    have hsub : S.filter (fun A : Grassmannian (ZMod 2) 2 V ↦
        (lineOf x₀ hx₀0).submodule ≤ A.submodule) ⊆
        Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦
          (lineOf x₀ hx₀0).submodule ≤ A.submodule) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hfull := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq]; exact hpL₀.ge)
    intro A hA
    have hA' : A ∈ Finset.univ.filter (fun B : Grassmannian (ZMod 2) 2 V ↦
        (lineOf x₀ hx₀0).submodule ≤ B.submodule) := by
      simpa [S_pt, lineOf_submodule] using hA
    rw [← hfull] at hA'
    exact (Finset.mem_filter.mp hA').1
  have hS_hyp_sub : S_hyp ⊆ S := fun A hA ↦ by
    have hAW := (Finset.mem_filter.mp hA).2
    obtain ⟨u, huA, hu0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (A.submodule_ne_bot_of_one_le (by decide))
    have hnot : ¬ A.submodule ≤ ZMod 2 ∙ u := fun hle ↦ by
      have := Submodule.finrank_mono hle
      rw [A.finrank_submodule, finrank_span_singleton hu0] at this; omega
    obtain ⟨v, hvA, hv_not⟩ := not_le_iff_exists_mem_notMem.mp hnot
    have hv0 : v ≠ 0 := fun h ↦ hv_not (h ▸ Submodule.zero_mem _)
    have huv : u ≠ v := fun h ↦ hv_not (h ▸ Submodule.mem_span_singleton_self u)
    have hpl : planeOf hu0 hv0 huv = A := Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
      (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huA))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvA)))
      (by rw [(planeOf hu0 hv0 huv).finrank_submodule, A.finrank_submodule]))
    have hsum12 := hplane u v hu0 hv0 huv
    rw [hpW_four (lineOf_submodule u hu0 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (hAW huA))),
      hpW_four (lineOf_submodule v hv0 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (hAW hvA))),
      hpW_four (lineOf_submodule (u + v) (add_ne_zero_of_ne huv) ▸
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (W.add_mem (hAW huA) (hAW hvA)))),
      hpl] at hsum12
    have hfA1 : f A = 1 := by by_contra hne; simp [hne] at hsum12
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfA1⟩
  have hdisj : Disjoint S_pt S_hyp := Finset.disjoint_left.mpr fun A h1 h2 ↦
    hx₀W ((Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
  have hS_pt_card : S_pt.card = 7 := by
    have heq : S_pt = Finset.univ.filter
        (fun A : Grassmannian (ZMod 2) 2 V ↦ (lineOf x₀ hx₀0).submodule ≤ A.submodule) := by
      ext A; simp [S_pt, lineOf_submodule, Submodule.span_singleton_le_iff_mem]
    rw [heq, card_grassmannian_two_through_line hV (lineOf x₀ hx₀0)]
  have hS_hyp_card : S_hyp.card = 7 := by
    rw [card_grassmannian_le_and_finrank_eq W 2, show Module.finrank (ZMod 2) W = 3 by omega,
      qBinom_two_three_two]
  have hS_eq : S_pt ∪ S_hyp = S := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hS_pt_sub hS_hyp_sub)
    (by rw [Finset.card_union_of_disjoint hdisj, hS_pt_card, hS_hyp_card, hcard14])
  refine ⟨x₀, W, hW_dim, hx₀W, ?_⟩
  ext A
  rw [PiLp.add_apply, pointIndicator_apply_ite, hyperplaneIndicator_apply_ite]
  have hmem_iff : f A = 1 ↔ A ∈ S_pt ∨ A ∈ S_hyp := by
    rw [← Finset.mem_union, hS_eq]; simp [S]
  by_cases hxA : x₀ ∈ A.submodule <;> by_cases hAW : A.submodule ≤ W
  · exact absurd (hAW hxA) hx₀W
  · simp [hxA, hAW, hmem_iff.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩))]
  · simp [hxA, hAW, hmem_iff.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAW⟩))]
  · have hnot : ¬ (A ∈ S_pt ∨ A ∈ S_hyp) := by
      simp only [S_pt, S_hyp, Finset.mem_filter, Finset.mem_univ, true_and, hAW, or_false]
      exact hxA
    simp [hxA, hAW, (hf_bool A).resolve_right (mt hmem_iff.mp hnot)]

private lemma classification_finrank_four_of_card_le {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (hV : Module.finrank (ZMod 2) V = 4)
    {f : Space (ZMod 2) V 2} (hf_bool : ∀ A, f A = 0 ∨ f A = 1) (hf_deg : f ∈ inclSubspace 2 1)
    (hcard : (Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦ f A = 1)).card ≤ 17) :
    f = 0 ∨
      (∃ x : V, x ≠ 0 ∧ f = pointIndicator x 2) ∨
      (∃ W : Submodule (ZMod 2) V,
        Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
        f = hyperplaneIndicator W 2) ∨
      (∃ (x : V) (W : Submodule (ZMod 2) V),
        Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
        x ∉ W ∧
        f = pointIndicator x 2 + hyperplaneIndicator W 2) := by
  classical
  let S : Finset (Grassmannian (ZMod 2) 2 V) := Finset.univ.filter (fun A ↦ f A = 1)
  have hsum_f : ∑ A : Grassmannian (ZMod 2) 2 V, f A = (S.card : ℝ) := by
    simpa [S] using
      sum_bool_filter_eq_card (fun A : Grassmannian (ZMod 2) 2 V ↦ f A) hf_bool (fun _ ↦ True)
  have hcard35 : Fintype.card (Grassmannian (ZMod 2) 2 V) = 35 := by
    rw [card_grassmannian, ZMod.card 2, hV, qBinom_two_four_two]
  obtain ⟨A₀⟩ := Fintype.card_pos_iff.mp (hcard35.symm ▸ by decide :
    0 < Fintype.card (Grassmannian (ZMod 2) 2 V))
  have hadj_nat (A : Grassmannian (ZMod 2) 2 V) :
      adjOp 2 f A =
        ((S.filter (fun B ↦
          Module.finrank (ZMod 2) ↥(A.submodule ⊓ B.submodule) + 1 = 2)).card : ℝ) := by
    rw [adjOp_apply_filter, sum_bool_filter_eq_card (fun B ↦ f B) hf_bool]
  have hdvd7 : 7 ∣ S.card := by
    have hev :=
      congrArg (fun v : Space (ZMod 2) V 2 ↦ v A₀) (adjOp_two_finrank_four hV hf_deg)
    rw [hadj_nat A₀, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      hsum_f, PiLp.toLp_apply] at hev
    set d₀ :=
      (S.filter (fun B ↦ Module.finrank (ZMod 2) ↥(A₀.submodule ⊓ B.submodule) + 1 = 2)).card
    rcases hf_bool A₀ with h0 | h1
    · rw [h0, mul_zero, zero_add, mul_one] at hev
      have hnat : 7 * d₀ = 3 * S.card := by
        have hev' : (7 : ℝ) * (d₀ : ℝ) = 3 * (S.card : ℝ) := by linarith
        exact_mod_cast hev'
      exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 3) ⟨d₀, hnat.symm⟩
    · rw [h1, mul_one, mul_one] at hev
      have hnat : 7 * d₀ = 21 + 3 * S.card := by
        have hev' : (7 : ℝ) * (d₀ : ℝ) = 21 + 3 * (S.card : ℝ) := by linarith
        exact_mod_cast hev'
      exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 3) ⟨d₀ - 3, by omega⟩
  have hcases : S.card = 0 ∨ S.card = 7 ∨ S.card = 14 := by
    change S.card ≤ 17 at hcard
    obtain ⟨m, hm⟩ := hdvd7
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> omega
  rcases hcases with hc0 | hc7 | hc14
  · left
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hc0
    ext A; exact (hf_bool A).resolve_right fun h1 ↦ by
      have : A ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [hS_empty] at this; exact Finset.notMem_empty _ this
  · right
    have hint_S : ∀ A ∈ S, ∀ B ∈ S, ¬ Disjoint A.submodule B.submodule := by
      intro A hA B hB hdisj
      rcases eq_or_ne B A with hBA | hne
      · have hd := Grassmannian.finrank_submodule A
        rw [hBA, disjoint_self] at hdisj
        rw [hdisj, finrank_bot] at hd; omega
      · have hev :=
          congrArg (fun v : Space (ZMod 2) V 2 ↦ v A) (adjOp_two_finrank_four hV hf_deg)
        rw [hadj_nat A, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
          smul_eq_mul, hsum_f, (Finset.mem_filter.mp hA).2, hc7, PiLp.toLp_apply] at hev
        have hdeg6 : (S.filter
            (fun C ↦ Module.finrank (ZMod 2) ↥(A.submodule ⊓ C.submodule) + 1 = 2)).card = 6 := by
          have hev' : ((S.filter
              (fun C ↦ Module.finrank (ZMod 2) ↥(A.submodule ⊓ C.submodule) + 1 = 2)).card : ℝ) =
              6 := by linarith
          exact_mod_cast hev'
        have hsub : S.filter
            (fun C ↦ Module.finrank (ZMod 2) ↥(A.submodule ⊓ C.submodule) + 1 = 2) ⊆
            S.erase A := fun C hC ↦ Finset.mem_erase.mpr ⟨fun hCA ↦ by
          have hd := (Finset.mem_filter.mp hC).2
          rw [hCA, inf_idem, Grassmannian.finrank_submodule A] at hd; omega,
            (Finset.mem_filter.mp hC).1⟩
        have heq_flt := Finset.eq_of_subset_of_card_le hsub
          (by rw [hdeg6, Finset.card_erase_of_mem hA, hc7])
        have hB_in : B ∈ S.filter
            (fun C ↦ Module.finrank (ZMod 2) ↥(A.submodule ⊓ C.submodule) + 1 = 2) :=
          heq_flt ▸ Finset.mem_erase.mpr ⟨hne, hB⟩
        have hd := (Finset.mem_filter.mp hB_in).2
        rw [disjoint_iff.mp hdisj, finrank_bot] at hd; omega
    rcases PaperLib.Combinatorics.SetFamily.exists_common_point_or_hyperplane_of_finrank_two hV
        (fun U hU ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hU) with ⟨A, _, rfl⟩
          exact Grassmannian.finrank_submodule A)
        (fun U₁ hU₁ U₂ hU₂ ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hU₁) with ⟨A, hA, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hU₂) with ⟨B, hB, rfl⟩
          exact hint_S A hA B hB) with ⟨P, hP_dim, hPA⟩ | ⟨W, hW_dim, hAW⟩
    · left
      have hP_ne : P ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hP_dim; omega
      obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
      have hP_eq : P = ZMod 2 ∙ x := (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxP))
        (by rw [finrank_span_singleton hx0, hP_dim])).symm
      let S_pt := Finset.univ.filter
        (fun A : Grassmannian (ZMod 2) 2 V ↦ (lineOf x hx0).submodule ≤ A.submodule)
      have heq_S : S = S_pt := Finset.eq_of_subset_of_card_le
        (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lineOf_submodule x hx0 ▸ hP_eq ▸ hPA A.submodule (Finset.mem_image_of_mem _ hA)⟩)
        (by rw [card_grassmannian_two_through_line hV (lineOf x hx0), hc7])
      refine ⟨x, hx0, ?_⟩
      ext A; rw [pointIndicator_apply_ite]
      by_cases hxA : x ∈ A.submodule
      · have hAS : A ∈ S := (Finset.ext_iff.mp heq_S A).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxA⟩)
        simp [hxA, (Finset.mem_filter.mp hAS).2]
      · have hnotS : A ∉ S := fun hAS ↦ hxA (by
          have hm := (Finset.mem_filter.mp ((Finset.ext_iff.mp heq_S A).mp hAS)).2
          simpa using hm)
        have hf0 : f A = 0 :=
          (hf_bool A).resolve_right (fun h1 ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        simp [hxA, hf0]
    · right; left
      let S_hyp := Finset.univ.filter (fun A : Grassmannian (ZMod 2) 2 V ↦ A.submodule ≤ W)
      have heq_S : S = S_hyp := Finset.eq_of_subset_of_card_le
        (fun A hA ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hAW A.submodule (Finset.mem_image_of_mem _ hA)⟩)
        (by rw [card_grassmannian_le_and_finrank_eq W 2, hW_dim, qBinom_two_three_two, hc7])
      refine ⟨W, by omega, ?_⟩
      ext A; rw [hyperplaneIndicator_apply_ite]
      by_cases hAW' : A.submodule ≤ W
      · have hAS : A ∈ S := (Finset.ext_iff.mp heq_S A).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAW'⟩)
        simp [hAW', (Finset.mem_filter.mp hAS).2]
      · have hnotS : A ∉ S := fun hAS ↦
          hAW' (Finset.mem_filter.mp ((Finset.ext_iff.mp heq_S A).mp hAS)).2
        have hf0 : f A = 0 :=
          (hf_bool A).resolve_right (fun h1 ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        simp [hAW', hf0]
  · right; right; right
    exact card_fourteen_step hV hf_bool hf_deg hc14

/-- **Base case ($\ell = 2, \dim_{\mathbb{F}_2} V = 4$) of the Filmus–Ihringer degree-$1$ Boolean
classification**: every $\{0, 1\}$-valued function $f$ in `GrassmannScheme.inclSubspace 2 1` on
$2$-planes in a $4$-dimensional $\mathbb{F}_2$-vector space satisfies (up to replacing $f$ by its
Boolean complement $\mathbf{1} - f$) one of the four canonical forms: $0$, `pointIndicator x 2`
($x \ne 0$), `hyperplaneIndicator W 2` ($\dim_{\mathbb{F}_2} W + 1 = \dim_{\mathbb{F}_2} V$), or
`pointIndicator x 2 + hyperplaneIndicator W 2` ($x \notin W$). -/
theorem boolean_degree_one_classification_finrank_four {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (hV : Module.finrank (ZMod 2) V = 4)
    {f : Space (ZMod 2) V 2} (hf_bool : ∀ A, f A = 0 ∨ f A = 1)
    (hf_deg : f ∈ inclSubspace 2 1) :
    ∃ h : Space (ZMod 2) V 2,
      (h = f ∨ h = WithLp.toLp 2 (fun L ↦ 1 - f L)) ∧
      (h = 0 ∨
        (∃ x : V, x ≠ 0 ∧ h = pointIndicator x 2) ∨
        (∃ W : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          h = hyperplaneIndicator W 2) ∨
        (∃ (x : V) (W : Submodule (ZMod 2) V),
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          x ∉ W ∧
          h = pointIndicator x 2 + hyperplaneIndicator W 2)) := by
  classical
  let S : Finset (Grassmannian (ZMod 2) 2 V) := Finset.univ.filter (fun A ↦ f A = 1)
  by_cases hle : S.card ≤ 17
  · exact ⟨f, Or.inl rfl, classification_finrank_four_of_card_le hV hf_bool hf_deg hle⟩
  · let f' : Space (ZMod 2) V 2 := WithLp.toLp 2 fun A ↦ 1 - f A
    have hf'_bool : ∀ A, f' A = 0 ∨ f' A = 1 := fun A ↦ by
      rcases hf_bool A with h0 | h1 <;> [right; left] <;> change 1 - f A = _ <;> linarith
    have hf'_deg : f' ∈ inclSubspace 2 1 := one_sub_mem_inclSubspace_one (by decide) hf_deg
    let S' : Finset (Grassmannian (ZMod 2) 2 V) := Finset.univ.filter (fun A ↦ f' A = 1)
    have hcard35 : Fintype.card (Grassmannian (ZMod 2) 2 V) = 35 := by
      rw [card_grassmannian, ZMod.card 2, hV, qBinom_two_four_two]
    have hS'_eq : S' = Finset.univ.filter (fun A ↦ ¬ f A = 1) := by
      ext A; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
      change 1 - f A = 1 ↔ ¬ f A = 1
      rcases hf_bool A with h0 | h1
      · constructor <;> intro _
        · rw [h0]; norm_num
        · rw [h0]; norm_num
      · constructor <;> intro h
        · linarith
        · exact absurd h1 h
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Grassmannian (ZMod 2) 2 V))) (p := fun A ↦ f A = 1)
    rw [Finset.card_univ, hcard35, ← hS'_eq] at hpart
    change S.card + S'.card = 35 at hpart
    change ¬ S.card ≤ 17 at hle
    have hle' : S'.card ≤ 17 := by omega
    exact ⟨f', Or.inr rfl, classification_finrank_four_of_card_le hV hf'_bool hf'_deg hle'⟩

end BaseCaseFinrankFour

/-! ### 2. Concrete non-vacuity and separation witnesses on `Fin 4 → ZMod 2` -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity and separation witnesses on $2$-planes in $\mathbb{F}_2^4$
($\ell = 2$): exhibits all four canonical forms ($0$, `pointIndicator`, `hyperplaneIndicator`, and
`pointIndicator + hyperplaneIndicator` with $x \notin W$) as $\{0, 1\}$-valued elements of
`inclSubspace 2 1`, together with an explicit $\{0, 1\}$-valued function outside
`inclSubspace 2 1`. -/
theorem exists_boolean_degree_one_witnesses_zmod_two_fin_four :
    Nontrivial (Fin 4 → ZMod 2) ∧
      ((∀ A : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2),
          (0 : Space (ZMod 2) (Fin 4 → ZMod 2) 2) A = 0 ∨
            (0 : Space (ZMod 2) (Fin 4 → ZMod 2) 2) A = 1) ∧
        (0 : Space (ZMod 2) (Fin 4 → ZMod 2) 2) ∈ inclSubspace 2 1) ∧
      (∃ x : Fin 4 → ZMod 2, x ≠ 0 ∧
        (∀ A, pointIndicator (F := ZMod 2) x 2 A = 0 ∨
          pointIndicator (F := ZMod 2) x 2 A = 1) ∧
        pointIndicator (F := ZMod 2) x 2 ∈ inclSubspace 2 1) ∧
      (∃ W : Submodule (ZMod 2) (Fin 4 → ZMod 2),
        Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) (Fin 4 → ZMod 2) ∧
        (∀ A, hyperplaneIndicator W 2 A = 0 ∨ hyperplaneIndicator W 2 A = 1) ∧
        hyperplaneIndicator W 2 ∈ inclSubspace 2 1) ∧
      (∃ (x : Fin 4 → ZMod 2) (W : Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) (Fin 4 → ZMod 2) ∧
        x ∉ W ∧
        (∀ A, (pointIndicator (F := ZMod 2) x 2 + hyperplaneIndicator (F := ZMod 2) W 2) A = 0 ∨
          (pointIndicator (F := ZMod 2) x 2 + hyperplaneIndicator (F := ZMod 2) W 2) A = 1) ∧
        pointIndicator (F := ZMod 2) x 2 + hyperplaneIndicator (F := ZMod 2) W 2 ∈
          inclSubspace 2 1) ∧
      (∃ g : Space (ZMod 2) (Fin 4 → ZMod 2) 2,
        (∀ A, g A = 0 ∨ g A = 1) ∧ g ∉ inclSubspace 2 1) := by
  classical
  let e₀ : Fin 4 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 4 → ZMod 2 := Pi.single 1 1
  have he₀0 : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have he₁0 : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 1
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ by simpa [e₀, e₁] using congrFun h 0
  let φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker φ
  have hW_dim : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    have hrange : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      exact ⟨c • e₀, by simp [φ, e₀]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at hrn
    dsimp [W]
    omega
  have he₀W : e₀ ∉ W := by
    change φ e₀ ≠ 0
    simp [φ, e₀]
  have hpt_hyp_bool : ∀ A : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2),
      (pointIndicator (F := ZMod 2) e₀ 2 + hyperplaneIndicator (F := ZMod 2) W 2) A = 0 ∨
        (pointIndicator (F := ZMod 2) e₀ 2 + hyperplaneIndicator (F := ZMod 2) W 2) A = 1 := by
    intro A
    rw [PiLp.add_apply, pointIndicator_apply_ite, hyperplaneIndicator_apply_ite]
    by_cases hxA : e₀ ∈ A.submodule <;> by_cases hAW : A.submodule ≤ W
    · exact absurd (hAW hxA) he₀W
    · right; simp [hxA, hAW]
    · right; simp [hxA, hAW]
    · left; simp [hxA, hAW]
  let A₀ : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) := planeOf he₀0 he₁0 he₀₁
  let g : Space (ZMod 2) (Fin 4 → ZMod 2) 2 :=
    WithLp.toLp 2 fun A ↦ if A = A₀ then (1 : ℝ) else 0
  have hg_bool : ∀ A, g A = 0 ∨ g A = 1 := fun A ↦ by
    change (if A = A₀ then (1 : ℝ) else 0) = 0 ∨ (if A = A₀ then (1 : ℝ) else 0) = 1
    by_cases hA : A = A₀ <;> simp [hA]
  have hg_not_deg : g ∉ inclSubspace 2 1 := by
    intro hg_deg
    have hadj := congrArg (fun v : Space (ZMod 2) (Fin 4 → ZMod 2) 2 ↦ v A₀)
      (adjOp_two_finrank_four (Module.finrank_fin_fun (ZMod 2)) hg_deg)
    have hlhs : adjOp 2 g A₀ = 0 := by
      rw [adjOp_apply_filter]
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      have hdim : Module.finrank (ZMod 2) ↥(A₀.submodule ⊓ B.submodule) + 1 = 2 :=
        (Finset.mem_filter.mp hB).2
      have hne : B ≠ A₀ := fun hBA ↦ by
        rw [hBA, inf_idem, A₀.finrank_submodule] at hdim
        omega
      change (if B = A₀ then (1 : ℝ) else 0) = 0
      simp [hne]
    have hsum_g : ∑ A : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2), g A = 1 := by
      change ∑ A : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2), (if A = A₀ then (1 : ℝ) else 0) = 1
      simp
    rw [hlhs, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      hsum_g, PiLp.toLp_apply] at hadj
    simp only [↓reduceIte] at hadj
    norm_num at hadj
  refine ⟨inferInstance,
    ⟨fun _ ↦ Or.inl rfl, Submodule.zero_mem _⟩,
    ⟨e₀, he₀0, fun A ↦ pointIndicator_zero_or_one e₀ 2 A,
      pointIndicator_mem_inclSubspace_one he₀0 2⟩,
    ⟨W, hW_dim, fun A ↦ hyperplaneIndicator_zero_or_one W 2 A,
      hyperplaneIndicator_mem_inclSubspace_one hW_dim (by decide)⟩,
    ⟨e₀, W, hW_dim, he₀W, hpt_hyp_bool,
      Submodule.add_mem _ (pointIndicator_mem_inclSubspace_one he₀0 2)
        (hyperplaneIndicator_mem_inclSubspace_one hW_dim (by decide))⟩,
    ⟨g, hg_bool, hg_not_deg⟩⟩

end Witnesses

end GrassmannScheme
