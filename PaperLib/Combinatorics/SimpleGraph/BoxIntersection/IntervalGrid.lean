module

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Basic

/-!
# Canonical Distinct-Endpoint Integer-Grid Representations of Finite Interval Graphs

Canonical distinct-endpoint grid representations `PaperLib.SimpleGraph.IntervalGridRepr` on
`Fin (2 * n) × Fin (2 * n)` above the diagonal for finite interval graphs on `Fin n` under
standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.IntervalGridRepr`,
  `PaperLib.SimpleGraph.IntervalGridRepr.endpointSumEquiv`,
  `PaperLib.SimpleGraph.IntervalGridRepr.card_filter_left_mem_or_right_mem_le`,
  `PaperLib.SimpleGraph.IntervalGridRepr.isClosedIntervalGraph`,
  `PaperLib.SimpleGraph.IsClosedIntervalGraph.exists_intervalGridRepr`,
  `PaperLib.SimpleGraph.isClosedIntervalGraph_iff_nonempty_intervalGridRepr`.

## References

* R. Diestel, *Graph Theory*, Springer, 2025, doi:10.1007/978-3-662-70107-2.
* D. Fulkerson and O. Gross, *Incidence matrices and interval graphs*, Pacific Journal of
  Mathematics (1965), doi:10.2140/pjm.1965.15.835.
* P. C. Gilmore and A. J. Hoffman, *A Characterization of Comparability Graphs and of Interval
  Graphs*, Canadian Journal of Mathematics (1964), doi:10.4153/cjm-1964-055-5.
* Clément Dallard, Vadim Lozin, Martin Milanič, Kenny Štorgel, Viktor Zamaraev, *Functionality
  of box intersection graphs*, arXiv:2301.09493 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.EuclideanSpace

private lemma exists_pos_le_sub_of_lt (S : Finset ℝ) :
    ∃ g > 0, ∀ a ∈ S, ∀ b ∈ S, b < a → g ≤ a - b := by
  classical
  let gaps : Finset ℝ := ((S ×ˢ S).image fun ab ↦ ab.1 - ab.2).filter (0 < ·)
  by_cases hne : gaps.Nonempty
  · refine ⟨gaps.min' hne, (Finset.mem_filter.mp (Finset.min'_mem gaps hne)).2,
      fun a ha b hb hlt ↦ Finset.min'_le gaps _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_pos.mpr hlt⟩)⟩
  · refine ⟨1, zero_lt_one, fun a ha b hb hlt ↦ absurd ⟨a - b, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_pos.mpr hlt⟩⟩ hne⟩

private lemma injective_perturb_fin {α : Type*} (x : α → ℝ) {k : ℕ} (e : α ≃ Fin k)
    {g δ s : ℝ} (hδ : 0 < δ) (h_lt : (k : ℝ) * δ < g)
    (hgap : ∀ a b : α, x a < x b → g ≤ x b - x a) (hs : s = 1 ∨ s = -1) :
    Function.Injective (fun a ↦ x a + s * ((e a : ℝ) + 1) * δ) := by
  intro a b hab
  dsimp only at hab
  have ha_pos : 0 < ((e a : ℝ) + 1) * δ := mul_pos (by positivity) hδ
  have hb_pos : 0 < ((e b : ℝ) + 1) * δ := mul_pos (by positivity) hδ
  have ha_le : ((e a : ℝ) + 1) * δ ≤ (k : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (e a).isLt) hδ.le
  have hb_le : ((e b : ℝ) + 1) * δ ≤ (k : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (e b).isLt) hδ.le
  rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
  · have hgab := hgap a b hlt
    rcases hs with rfl | rfl <;> linarith
  · have hcast : (e a : ℝ) = (e b : ℝ) := by
      rcases hs with rfl | rfl
      · have hmul : (((e a : ℝ) + 1) - ((e b : ℝ) + 1)) * δ = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0 <;> linarith
      · have hmul : (((e b : ℝ) + 1) - ((e a : ℝ) + 1)) * δ = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0 <;> linarith
    exact e.injective (Fin.ext (Nat.cast_injective hcast))
  · have hgba := hgap b a hgt
    rcases hs with rfl | rfl <;> linarith

/-- A canonical distinct-endpoint grid representation of a simple graph `G` on `Fin n`, assigning
each vertex `v` an integer interval `[left v, right v]` with endpoints in `Fin (2 * n)` such that
all `2 * n` endpoints are pairwise distinct, `left v < right v`, and adjacency coincides with
strict interval overlap. -/
@[ext] structure IntervalGridRepr {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Left endpoint index in `Fin (2 * n)` for each vertex. -/
  left : Fin n → Fin (2 * n)
  /-- Right endpoint index in `Fin (2 * n)` for each vertex. -/
  right : Fin n → Fin (2 * n)
  /-- Every interval has strictly positive length. -/
  left_lt_right : ∀ v : Fin n, left v < right v
  /-- Distinct vertices have distinct left endpoints. -/
  left_injective : Function.Injective left
  /-- Distinct vertices have distinct right endpoints. -/
  right_injective : Function.Injective right
  /-- No left endpoint coincides with any right endpoint. -/
  left_ne_right : ∀ u v : Fin n, left u ≠ right v
  /-- Distinct vertices are adjacent if and only if their intervals overlap strictly. -/
  adj_iff : ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ left u < right v ∧ left v < right u)

namespace IntervalGridRepr

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Because all `2 * n` left and right endpoints of `R : IntervalGridRepr G` are pairwise distinct,
`Sum.elim R.left R.right` is a bijection `Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
@[expose] noncomputable def endpointSumEquiv (R : IntervalGridRepr G) :
    Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  Equiv.ofBijective (Sum.elim R.left R.right) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [two_mul]⟩
    rintro (u | u) (v | v) h
    · exact congrArg Sum.inl (R.left_injective h)
    · exact absurd h (R.left_ne_right u v)
    · exact absurd h.symm (R.left_ne_right v u)
    · exact congrArg Sum.inr (R.right_injective h)

@[simp] lemma endpointSumEquiv_inl (R : IntervalGridRepr G) (v : Fin n) :
    R.endpointSumEquiv (Sum.inl v) = R.left v := by
  simp [endpointSumEquiv]

@[simp] lemma endpointSumEquiv_inr (R : IntervalGridRepr G) (v : Fin n) :
    R.endpointSumEquiv (Sum.inr v) = R.right v := by
  simp [endpointSumEquiv]

/-- At most `#S` vertices can have their left or right endpoint belonging to a given endpoint set
`S ⊆ Fin (2 * n)`. -/
theorem card_filter_left_mem_or_right_mem_le (R : IntervalGridRepr G) (S : Finset (Fin (2 * n))) :
    #(Finset.univ.filter fun v : Fin n ↦ R.left v ∈ S ∨ R.right v ∈ S) ≤ #S := by
  classical
  let f : Fin n → Fin (2 * n) := fun v ↦ if R.left v ∈ S then R.left v else R.right v
  have hf_inj : Function.Injective f := by
    intro u v huv
    dsimp only [f] at huv
    split_ifs at huv with hu hv hv
    · exact R.left_injective huv
    · exact absurd huv (R.left_ne_right u v)
    · exact absurd huv.symm (R.left_ne_right v u)
    · exact R.right_injective huv
  let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ R.left v ∈ S ∨ R.right v ∈ S
  have hsub : A.image f ⊆ S := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have hmem := (Finset.mem_filter.mp hv).2
    dsimp only [f]
    split_ifs with hl
    · exact hl
    · exact hmem.resolve_left hl
  exact (Finset.card_image_of_injective A hf_inj).symm.trans_le (Finset.card_le_card hsub)

/-- Every graph on `Fin n` admitting an `IntervalGridRepr` is a closed-interval graph. -/
theorem isClosedIntervalGraph (R : IntervalGridRepr G) : IsClosedIntervalGraph G := by
  rw [isClosedIntervalGraph_iff_le]
  refine ⟨fun v ↦ (R.left v : ℝ), fun v ↦ (R.right v : ℝ),
    fun v ↦ Nat.cast_le.mpr (R.left_lt_right v).le, fun u v huv ↦ ?_⟩
  rw [R.adj_iff u v huv]
  have hne₁ : (R.left u : ℕ) ≠ (R.right v : ℕ) := fun h ↦ R.left_ne_right u v (Fin.ext h)
  have hne₂ : (R.left v : ℕ) ≠ (R.right u : ℕ) := fun h ↦ R.left_ne_right v u (Fin.ext h)
  simp only [Nat.cast_le, Fin.lt_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩,
    fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hne₁, lt_of_le_of_ne h2 hne₂⟩⟩

end IntervalGridRepr

/-- Every finite closed-interval graph on `Fin n` admits a canonical distinct-endpoint grid
representation `IntervalGridRepr` in `Fin (2 * n)`. -/
theorem IsClosedIntervalGraph.exists_intervalGridRepr {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsClosedIntervalGraph G) : Nonempty (IntervalGridRepr G) := by
  classical
  obtain ⟨l₀, r₀, hlr₀, hadj₀⟩ := isClosedIntervalGraph_iff_le.mp hG
  let S₀ : Finset ℝ := Finset.univ.image (Sum.elim l₀ r₀)
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_le_sub_of_lt S₀
  have hl_mem : ∀ v : Fin n, l₀ v ∈ S₀ := fun v ↦
    Finset.mem_image.mpr ⟨Sum.inl v, Finset.mem_univ _, rfl⟩
  have hr_mem : ∀ v : Fin n, r₀ v ∈ S₀ := fun v ↦
    Finset.mem_image.mpr ⟨Sum.inr v, Finset.mem_univ _, rfl⟩
  let δ : ℝ := m / (2 * (n : ℝ) + 3)
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have hδ_pos : 0 < δ := div_pos hm_pos hden_pos
  have h2n_lt : 2 * (n : ℝ) * δ < m := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_iff₀ hden_pos]
    nlinarith [hm_pos]
  have hn_lt : (n : ℝ) * δ < m := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_pos.le]
  let l₁ : Fin n → ℝ := fun v ↦ l₀ v + (-1 : ℝ) * ((v : ℝ) + 1) * δ
  let r₁ : Fin n → ℝ := fun v ↦ r₀ v + (1 : ℝ) * ((v : ℝ) + 1) * δ
  have hv_pos : ∀ v : Fin n, 0 < ((v : ℝ) + 1) * δ := fun v ↦ mul_pos (by positivity) hδ_pos
  have hv_le : ∀ v : Fin n, ((v : ℝ) + 1) * δ ≤ (n : ℝ) * δ := fun v ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast v.isLt) hδ_pos.le
  have hl₁_lt_r₁ : ∀ v : Fin n, l₁ v < r₁ v := fun v ↦ by
    dsimp only [l₁, r₁]
    linarith [hlr₀ v, hv_pos v]
  have hl₁_inj : Function.Injective l₁ :=
    injective_perturb_fin l₀ (Equiv.refl _) hδ_pos hn_lt
      (fun a b hlt ↦ hm_le _ (hl_mem b) _ (hl_mem a) hlt) (Or.inr rfl)
  have hr₁_inj : Function.Injective r₁ :=
    injective_perturb_fin r₀ (Equiv.refl _) hδ_pos hn_lt
      (fun a b hlt ↦ hm_le _ (hr_mem b) _ (hr_mem a) hlt) (Or.inl rfl)
  have hlr₁_iff : ∀ u v : Fin n, l₁ u < r₁ v ↔ l₀ u ≤ r₀ v := by
    intro u v
    dsimp only [l₁, r₁]
    refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith [hv_pos u, hv_pos v]⟩
    by_contra hnot
    have hm_uv := hm_le _ (hl_mem u) _ (hr_mem v) (lt_of_not_ge hnot)
    linarith [hv_le u, hv_le v, h2n_lt]
  have hl₁_ne_r₁ : ∀ u v : Fin n, l₁ u ≠ r₁ v := by
    intro u v heq
    by_cases hle : l₀ u ≤ r₀ v
    · exact ((hlr₁_iff u v).mpr hle).ne heq
    · have hm_uv := hm_le _ (hl_mem u) _ (hr_mem v) (lt_of_not_ge hle)
      dsimp only [l₁, r₁] at heq
      linarith [hv_le u, hv_le v, h2n_lt]
  let f : Fin n ⊕ Fin n → ℝ := Sum.elim l₁ r₁
  have hf_inj : Function.Injective f := by
    rintro (u | u) (v | v) h
    · exact congrArg Sum.inl (hl₁_inj h)
    · exact absurd h (hl₁_ne_r₁ u v)
    · exact absurd h.symm (hl₁_ne_r₁ v u)
    · exact congrArg Sum.inr (hr₁_inj h)
  let S : Finset ℝ := Finset.univ.image f
  have hS_card : #S = 2 * n := by
    rw [Finset.card_image_of_injective _ hf_inj]
    simp [two_mul]
  let iso : S ≃o Fin (2 * n) := (S.orderIsoOfFin hS_card).symm
  have hmem_l : ∀ v : Fin n, l₁ v ∈ S := fun v ↦
    Finset.mem_image.mpr ⟨Sum.inl v, Finset.mem_univ _, rfl⟩
  have hmem_r : ∀ v : Fin n, r₁ v ∈ S := fun v ↦
    Finset.mem_image.mpr ⟨Sum.inr v, Finset.mem_univ _, rfl⟩
  refine ⟨{
    left := fun v ↦ iso ⟨l₁ v, hmem_l v⟩
    right := fun v ↦ iso ⟨r₁ v, hmem_r v⟩
    left_lt_right := fun v ↦ iso.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (hl₁_lt_r₁ v))
    left_injective := fun u v h ↦ hl₁_inj (congrArg Subtype.val (iso.injective h))
    right_injective := fun u v h ↦ hr₁_inj (congrArg Subtype.val (iso.injective h))
    left_ne_right := fun u v h ↦ hl₁_ne_r₁ u v (congrArg Subtype.val (iso.injective h))
    adj_iff := fun u v huv ↦ by
      rw [hadj₀ u v huv, iso.lt_iff_lt, iso.lt_iff_lt, Subtype.mk_lt_mk, Subtype.mk_lt_mk,
        hlr₁_iff u v, hlr₁_iff v u] }⟩

/-- A simple graph on `Fin n` is a closed-interval graph if and only if it admits a
distinct-endpoint grid representation `IntervalGridRepr`. -/
theorem isClosedIntervalGraph_iff_nonempty_intervalGridRepr {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsClosedIntervalGraph G ↔ Nonempty (IntervalGridRepr G) :=
  ⟨IsClosedIntervalGraph.exists_intervalGridRepr, fun ⟨R⟩ ↦ R.isClosedIntervalGraph⟩

end PaperLib.SimpleGraph
