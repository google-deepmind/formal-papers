module

public import PaperLib.Geometry.Toric.NewtonPolygon
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.PiLex

/-!
# Generic Irreducibility of Planar Lattice-Polygon Laurent Polynomials

For a finite set $S \subset \mathbb{Z}^2$ whose Newton polygon $P = \mathrm{conv}(i_2(S))$ has
nonempty interior and lattice point set $L = P \cap \mathbb{Z}^2$, this module proves under
standard Lean axioms that generic bivariate Laurent polynomials supported in $L$ are irreducible
in $\mathbb{C}[\mathbb{Z}^2]$: there exists a nonzero homogeneous polynomial
$\Delta \in \mathbb{C}[X_m : m \in L]$ such that $\Delta(c) \neq 0$ implies
$\sum_{m \in L} c(m) \chi^m$ is irreducible in $\mathbb{C}[\mathbb{Z}^2]$.

## Main results

- `PaperLib.AlgebraicGeometry.add_mem_newtonPolygonHull_of_mul`: Ostrowski support-sum
  containment for Laurent polynomial factorizations inside a half-space-presented Newton polygon.
- `PaperLib.AlgebraicGeometry.card_add_sub_one_lt_of_not_collinear`: strict sumset cardinality
  bound $|A_1| + |A_2| - 1 < |L|$ whenever $|A_1|, |A_2| \ge 2$, $A_1 + A_2 \subseteq L$, and
  $L$ is non-collinear.
- `PaperLib.AlgebraicGeometry.exists_irreducibility_poly`: existence of a nonzero homogeneous
  irreducibility discriminant polynomial on $\mathbb{C}^L$ under standard Lean axioms.

## References

- D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, GSM **124**, AMS, 2011, Section 10.5.
- A. G. Khovanskii, Funct. Anal. Appl. **11** (1977), 289–296 (DOI: `10.1007/bf01077143`).
- A. Ostrowski, *Über die Bedeutung der Theorie der konvexen Polyeder für die formale Algebra*,
  Jahresber. DMV **30** (1921), 98–99.
-/

public section
noncomputable section

open MvPolynomial TauCeti.Toric

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Monomial-Support Helpers & Units in $\mathbb{C}[\mathbb{Z}^2]$ -/

private lemma coeff_finset_sum_irr {ι G : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℂ G) (m : G) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma laurentSupport_nonempty_of_ne_zero {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hf : f ≠ 0) : (laurentSupport f).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hf; ext m
  by_contra hm
  have hmem : m ∈ laurentSupport f := (mem_laurentSupport_iff f m).2 hm
  rw [hemp] at hmem; exact Finset.notMem_empty m hmem

private lemma isUnit_laurent_iff_card_eq_one {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hf : f ≠ 0) : IsUnit f ↔ (laurentSupport f).card = 1 := by
  classical
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    let emb : (Fin 2 → ℤ) ↪ Lex (Fin 2 → ℤ) := ⟨toLex, toLex.injective⟩
    have extr (g : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (hg : g.coeff.support.Nonempty) :
        ∃ a b : Fin 2 → ℤ, a ∈ g.coeff.support ∧ b ∈ g.coeff.support ∧
          ∀ m ∈ g.coeff.support, toLex a ≤ toLex m ∧ toLex m ≤ toLex b := by
      refine ⟨ofLex ((g.coeff.support.map emb).min' hg.map),
        ofLex ((g.coeff.support.map emb).max' hg.map),
        by simpa [emb] using Finset.min'_mem (g.coeff.support.map emb) hg.map,
        by simpa [emb] using Finset.max'_mem (g.coeff.support.map emb) hg.map, fun m hm ↦ ?_⟩
      have hm' : toLex m ∈ g.coeff.support.map emb := Finset.mem_map_of_mem emb hm
      exact ⟨by simpa using Finset.min'_le _ _ hm', by simpa using Finset.le_max' _ _ hm'⟩
    obtain ⟨u_min, u_max, hu_min, hu_max, hle_u⟩ := extr u
      (Finsupp.support_nonempty_iff.2 fun h ↦ by simp [AddMonoidAlgebra.coeff_eq_zero.1 h] at huv)
    obtain ⟨v_min, v_max, hv_min, hv_max, hle_v⟩ := extr v
      (Finsupp.support_nonempty_iff.2 fun h ↦ by simp [AddMonoidAlgebra.coeff_eq_zero.1 h] at huv)
    have hzero {u₀ v₀ : Fin 2 → ℤ} (hu₀ : u₀ ∈ u.coeff.support) (hv₀ : v₀ ∈ v.coeff.support)
        (huniq : ∀ a ∈ u.coeff.support, ∀ b ∈ v.coeff.support, a + b = u₀ + v₀ →
          a = u₀ ∧ b = v₀) : u₀ + v₀ = 0 := by
      have hc : (u * v).coeff (u₀ + v₀) = u.coeff u₀ * v.coeff v₀ := by
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single u₀]
        · rw [Finsupp.sum_eq_single v₀]
          · simp
          · intro b _ hne; simp [hne]
          · intro hnot; exact absurd hnot (Finsupp.mem_support_iff.1 hv₀)
        · intro a ha hne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun b hb ↦ ?_
          simp [show a + b ≠ u₀ + v₀ from fun hs ↦
            hne (huniq a (Finsupp.mem_support_iff.2 ha) b hb hs).1]
        · intro hnot; exact absurd hnot (Finsupp.mem_support_iff.1 hu₀)
      have hne : (u * v).coeff (u₀ + v₀) ≠ 0 :=
        hc ▸ mul_ne_zero (Finsupp.mem_support_iff.1 hu₀) (Finsupp.mem_support_iff.1 hv₀)
      rw [huv, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
      simpa using hne
    have hmin0 : u_min + v_min = 0 := hzero hu_min hv_min fun a ha b hb hs ↦ by
      have hlex : toLex a + toLex b = toLex u_min + toLex v_min := by
        simpa [toLex_add] using congrArg toLex hs
      exact ⟨toLex.injective (le_antisymm (le_of_add_le_add_right
          (hlex.le.trans (add_le_add le_rfl (hle_v b hb).1))) (hle_u a ha).1),
        toLex.injective (le_antisymm (le_of_add_le_add_left
          (hlex.le.trans (add_le_add (hle_u a ha).1 le_rfl))) (hle_v b hb).1)⟩
    have hmax0 : u_max + v_max = 0 := hzero hu_max hv_max fun a ha b hb hs ↦ by
      have hlex : toLex a + toLex b = toLex u_max + toLex v_max := by
        simpa [toLex_add] using congrArg toLex hs
      exact ⟨toLex.injective (le_antisymm (hle_u a ha).2
          (le_of_add_le_add_right ((add_le_add le_rfl (hle_v b hb).2).trans hlex.ge))),
        toLex.injective (le_antisymm (hle_v b hb).2
          (le_of_add_le_add_left ((add_le_add (hle_u a ha).2 le_rfl).trans hlex.ge)))⟩
    have hminmax : toLex u_max ≤ toLex u_min := le_of_add_le_add_right
      ((add_le_add le_rfl (hle_v v_max hv_max).1).trans
        (by rw [← toLex_add, ← toLex_add, hmax0, hmin0]))
    have hsupp : laurentSupport u = {u_min} := by
      ext m; rw [mem_laurentSupport_iff, Finset.mem_singleton]
      refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ Finsupp.mem_support_iff.1 hu_min⟩
      have hm' : m ∈ u.coeff.support := Finsupp.mem_support_iff.2 hm
      exact toLex.injective (le_antisymm ((hle_u m hm').2.trans hminmax) (hle_u m hm').1)
    rw [hsupp, Finset.card_singleton]
  · intro hcard
    obtain ⟨m, hm⟩ := Finset.card_eq_one.1 hcard
    have hcm : f.coeff m ≠ 0 := (mem_laurentSupport_iff f m).1 (hm ▸ Finset.mem_singleton_self m)
    have hfeq : f = AddMonoidAlgebra.single m (f.coeff m) := by
      ext m'; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with heq
      · subst heq; rfl
      · by_contra hne
        have hmem : m' ∈ laurentSupport f := (mem_laurentSupport_iff f m').2 hne
        rw [hm, Finset.mem_singleton] at hmem; exact heq hmem
    rw [hfeq]
    exact ⟨⟨AddMonoidAlgebra.single m (f.coeff m), AddMonoidAlgebra.single (-m) (f.coeff m)⁻¹,
      by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hcm]; rfl,
      by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, inv_mul_cancel₀ hcm]; rfl⟩, rfl⟩

/-! ### 2. Ostrowski Support-Sum Containment -/

private lemma exists_min_dot_lex (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (n : Fin 2 → ℤ) :
    ∃ a₀ ∈ A, ∀ a ∈ A, planarDot a₀ n < planarDot a n ∨
      (planarDot a₀ n = planarDot a n ∧ toLex a₀ ≤ toLex a) := by
  classical
  obtain ⟨m_val, hm_mem, hm_min⟩ := Finset.exists_min_image A (fun a ↦ planarDot a n) hA
  let A_min : Finset (Fin 2 → ℤ) := A.filter fun a ↦ planarDot a n = planarDot m_val n
  have hAmin_ne : A_min.Nonempty := ⟨m_val, Finset.mem_filter.2 ⟨hm_mem, rfl⟩⟩
  let emb : (Fin 2 → ℤ) ↪ Lex (Fin 2 → ℤ) := ⟨toLex, toLex.injective⟩
  let a₀ : Fin 2 → ℤ := ofLex ((A_min.map emb).min' hAmin_ne.map)
  have ha₀_min : a₀ ∈ A_min := by
    simpa [a₀, emb] using Finset.min'_mem (A_min.map emb) hAmin_ne.map
  have ha₀_A : a₀ ∈ A := (Finset.mem_filter.1 ha₀_min).1
  have ha₀_dot : planarDot a₀ n = planarDot m_val n := (Finset.mem_filter.1 ha₀_min).2
  refine ⟨a₀, ha₀_A, fun a ha ↦ ?_⟩
  have hle : planarDot a₀ n ≤ planarDot a n := ha₀_dot.symm ▸ hm_min a ha
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have ha_min : a ∈ A_min := Finset.mem_filter.2 ⟨ha, heq.symm.trans ha₀_dot⟩
    simpa [a₀, emb] using
      Finset.min'_le (A_min.map emb) (toLex a) (Finset.mem_map_of_mem emb ha_min)

/-- **Ostrowski support-sum containment**: if $g \cdot h$ is supported inside a lattice polygon $P$
presented by finite integer half-spaces, then $\mathrm{supp}(g) + \mathrm{supp}(h) \subseteq P$. -/
theorem add_mem_newtonPolygonHull_of_mul
    {S L : Finset (Fin 2 → ℤ)}
    (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S)
    {ι : Type*} (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hPoly : ∀ x : Fin 2 → ℝ, x ∈ newtonPolygonHull S ↔
      ∀ j : ι, b j ≤ x 0 * (u j 0 : ℝ) + x 1 * (u j 1 : ℝ))
    {g h : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hgh : laurentSupport (g * h) ⊆ L)
    {a b' : Fin 2 → ℤ} (ha : a ∈ laurentSupport g) (hb : b' ∈ laurentSupport h) :
    a + b' ∈ L := by
  classical
  rw [hL, hPoly]
  intro j
  obtain ⟨a₀, ha₀, ha₀_min⟩ := exists_min_dot_lex (laurentSupport g) ⟨a, ha⟩ (u j)
  obtain ⟨b₀, hb₀, hb₀_min⟩ := exists_min_dot_lex (laurentSupport h) ⟨b', hb⟩ (u j)
  have huniq : ∀ x ∈ g.coeff.support, ∀ y ∈ h.coeff.support, x + y = a₀ + b₀ → x = a₀ ∧ y = b₀ := by
    intro x hx y hy hxy
    have hx' : x ∈ laurentSupport g := (mem_laurentSupport_iff g x).2 (Finsupp.mem_support_iff.1 hx)
    have hy' : y ∈ laurentSupport h := (mem_laurentSupport_iff h y).2 (Finsupp.mem_support_iff.1 hy)
    have hdot : planarDot x (u j) + planarDot y (u j) =
        planarDot a₀ (u j) + planarDot b₀ (u j) := by
      rw [← planarDot_add_left, hxy, planarDot_add_left]
    rcases ha₀_min x hx' with hax | ⟨hax_eq, hax_lex⟩
    · rcases hb₀_min y hy' with hby | ⟨hby_eq, _⟩ <;> omega
    · rcases hb₀_min y hy' with hby | ⟨hby_eq, hby_lex⟩
      · omega
      · have hlex : toLex x + toLex y = toLex a₀ + toLex b₀ := by
          simpa [toLex_add] using congrArg toLex hxy
        exact ⟨toLex.injective (le_antisymm (le_of_add_le_add_right
            (hlex.le.trans (add_le_add le_rfl hby_lex))) hax_lex),
          toLex.injective (le_antisymm (le_of_add_le_add_left
            (hlex.le.trans (add_le_add hax_lex le_rfl))) hby_lex)⟩
  have hcoeff : (g * h).coeff (a₀ + b₀) = g.coeff a₀ * h.coeff b₀ := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single a₀]
    · rw [Finsupp.sum_eq_single b₀]
      · simp
      · intro y _ hne; simp [hne]
      · intro hnot; exact absurd hnot (mem_laurentSupport_iff h b₀ |>.1 hb₀)
    · intro x hx hne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun y hy ↦ ?_
      simp [show x + y ≠ a₀ + b₀ from fun hs ↦
        hne (huniq x (Finsupp.mem_support_iff.2 hx) y hy hs).1]
    · intro hnot; exact absurd hnot (mem_laurentSupport_iff g a₀ |>.1 ha₀)
  have hmem_gh : a₀ + b₀ ∈ laurentSupport (g * h) := by
    rw [mem_laurentSupport_iff, hcoeff]
    exact mul_ne_zero ((mem_laurentSupport_iff g a₀).1 ha₀) ((mem_laurentSupport_iff h b₀).1 hb₀)
  have hbound : b j ≤ (intCastVec (a₀ + b₀)) 0 * (u j 0 : ℝ) +
      (intCastVec (a₀ + b₀)) 1 * (u j 1 : ℝ) :=
    (hPoly _).1 ((hL _).1 (hgh hmem_gh)) j
  have hda : planarDot a₀ (u j) ≤ planarDot a (u j) := by
    rcases ha₀_min a ha with hlt | ⟨heq, _⟩ <;> omega
  have hdb : planarDot b₀ (u j) ≤ planarDot b' (u j) := by
    rcases hb₀_min b' hb with hlt | ⟨heq, _⟩ <;> omega
  have hle_dot : planarDot (a₀ + b₀) (u j) ≤ planarDot (a + b') (u j) := by
    rw [planarDot_add_left, planarDot_add_left]; omega
  have hle_real : ((planarDot (a₀ + b₀) (u j) : ℤ) : ℝ) ≤
      ((planarDot (a + b') (u j) : ℤ) : ℝ) := by exact_mod_cast hle_dot
  have hcast (m : Fin 2 → ℤ) : (intCastVec m) 0 * (u j 0 : ℝ) + (intCastVec m) 1 * (u j 1 : ℝ) =
      ((planarDot m (u j) : ℤ) : ℝ) := by simp [planarDot_def]
  rw [hcast] at hbound ⊢
  linarith

/-! ### 3. Strict Sumset Cardinality Bound for Non-Collinear Targets -/

private lemma exists_noncollinear_triple_of_interior_nonempty
    {S L : Finset (Fin 2 → ℤ)} (hInt : (interior (newtonPolygonHull S)).Nonempty)
    (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S) :
    ∃ p₀ ∈ L, ∃ p₁ ∈ L, ∃ p₂ ∈ L,
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0 := by
  by_contra hcol
  push Not at hcol
  obtain ⟨x, hx⟩ := hInt
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact Set.notMem_empty x ((by simp [hemp, newtonPolygonHull_def] :
      newtonPolygonHull S = ∅) ▸ interior_subset hx)
  have hSL : S ⊆ L := fun m hm ↦ (hL m).2 (subset_newtonPolygonHull S ⟨m, hm, rfl⟩)
  obtain ⟨p₀, hp₀S⟩ := hS_ne
  have hp₀ : p₀ ∈ L := hSL hp₀S
  by_cases h1 : ∀ p ∈ S, p = p₀
  · have hsub : newtonPolygonHull S ⊆ {intCastVec p₀} := by
      rw [newtonPolygonHull_def]
      refine convexHull_min ?_ (convex_singleton _)
      rintro _ ⟨m, hm, rfl⟩; simp [h1 m hm]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (interior_mono hsub hx))
    have h0 : x = intCastVec p₀ := hball (Metric.mem_ball_self hε)
    have h1' : x + ![ε / 2, 0] = intCastVec p₀ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> [simp [abs_of_pos hε, half_lt_self hε]; simp [hε]])
    have := congrFun (h1'.trans h0.symm) 0
    simp only [Pi.add_apply, Matrix.cons_val_zero] at this; linarith
  · push Not at h1
    obtain ⟨p₁, hp₁S, h10⟩ := h1
    have hp₁ : p₁ ∈ L := hSL hp₁S
    let v : Fin 2 → ℝ := ![(p₁ 0 - p₀ 0 : ℝ), (p₁ 1 - p₀ 1 : ℝ)]
    let φ (y : Fin 2 → ℝ) : ℝ :=
      v 0 * (y 1 - (p₀ 1 : ℝ)) - v 1 * (y 0 - (p₀ 0 : ℝ))
    have hsub : newtonPolygonHull S ⊆ {y : Fin 2 → ℝ | φ y = 0} := by
      rw [newtonPolygonHull_def]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨m, hmS, rfl⟩
        have hdet := hcol p₀ hp₀ p₁ hp₁ m (hSL hmS)
        have hdetR : ((p₁ 0 - p₀ 0 : ℤ) : ℝ) * ((m 1 - p₀ 1 : ℤ) : ℝ) -
            ((p₁ 1 - p₀ 1 : ℤ) : ℝ) * ((m 0 - p₀ 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hdet
        simp only [Set.mem_ofPred_eq, φ, v, intCastVec_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        push_cast at hdetR; exact hdetR
      · intro y₁ hy₁ y₂ hy₂ a b _ _ hab
        simp only [Set.mem_ofPred_eq, φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
        linear_combination a * hy₁ + b * hy₂ + (v 0 * (p₀ 1 : ℝ) - v 1 * (p₀ 0 : ℝ)) * hab
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (interior_mono hsub hx))
    have hx0 : φ x = 0 := hball (Metric.mem_ball_self hε)
    have hvnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h; apply h10; ext i; fin_cases i
      · have h0 : (p₁ 0 : ℝ) - (p₀ 0 : ℝ) = 0 := h.1
        exact_mod_cast sub_eq_zero.1 h0
      · have h1' : (p₁ 1 : ℝ) - (p₀ 1 : ℝ) = 0 := h.2
        exact_mod_cast sub_eq_zero.1 h1'
    rcases hvnz with hv0 | hv1
    · have hmem : φ (x + ![0, ε / 2]) = 0 := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
        intro i; fin_cases i <;> [simp [hε]; simp [abs_of_pos hε, half_lt_self hε]])
      simp only [φ, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hmem
      have : v 0 * (ε / 2) = 0 := by linarith
      exact (mul_ne_zero hv0 (half_pos hε).ne') this
    · have hmem : φ (x + ![ε / 2, 0]) = 0 := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
        intro i; fin_cases i <;> [simp [abs_of_pos hε, half_lt_self hε]; simp [hε]])
      simp only [φ, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hmem
      have : v 1 * (ε / 2) = 0 := by linarith
      exact (mul_ne_zero hv1 (half_pos hε).ne') this

private lemma orderIso_fin_eq_id {n : ℕ} (e : Fin n ≃o Fin n) (i : Fin n) : e i = i := by
  have hle : ∀ (f : Fin n ≃o Fin n) (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro f k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := f.strictMono (by simp [Fin.lt_def])
      rw [Fin.lt_def] at h2; omega
  have h1 : i.val ≤ (e i).val := hle e i.val i.isLt
  have h2 : (e i).val ≤ i.val := by
    have h := hle e.symm (e i).val (e i).isLt
    simpa only [Fin.eta, OrderIso.symm_apply_apply] using h
  exact Fin.ext (le_antisymm h2 h1)

/-- **Strict sumset cardinality bound**: if $A_1, A_2 \subset \mathbb{Z}^2$ have size at least $2$,
$A_1 + A_2 \subseteq L$, and $L$ contains three non-collinear lattice points, then
$|A_1| + |A_2| - 1 < |L|$. -/
theorem card_add_sub_one_lt_of_not_collinear
    {A₁ A₂ L : Finset (Fin 2 → ℤ)} (hA₁ : 2 ≤ A₁.card) (hA₂ : 2 ≤ A₂.card)
    (hsum : ∀ a ∈ A₁, ∀ b ∈ A₂, a + b ∈ L)
    (hnc : ∃ p₀ ∈ L, ∃ p₁ ∈ L, ∃ p₂ ∈ L,
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    A₁.card + A₂.card - 1 < L.card := by
  classical
  let emb : (Fin 2 → ℤ) ↪ Lex (Fin 2 → ℤ) := ⟨toLex, toLex.injective⟩
  set p := A₁.card; set q := A₂.card
  let e₁ : Fin p ≃o (A₁.map emb) := (A₁.map emb).orderIsoOfFin (by simp [p])
  let e₂ : Fin q ≃o (A₂.map emb) := (A₂.map emb).orderIsoOfFin (by simp [q])
  let a : Fin p → Fin 2 → ℤ := fun i ↦ ofLex (e₁ i).val
  let b : Fin q → Fin 2 → ℤ := fun j ↦ ofLex (e₂ j).val
  have ha_mem (i : Fin p) : a i ∈ A₁ := by
    obtain ⟨x, hx, hx_eq⟩ := Finset.mem_map.1 (e₁ i).property
    simpa [a, ← hx_eq, emb] using hx
  have hb_mem (j : Fin q) : b j ∈ A₂ := by
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_map.1 (e₂ j).property
    simpa [b, ← hy_eq, emb] using hy
  have ha_strict : StrictMono (fun i ↦ toLex (a i)) :=
    fun _ _ h ↦ by simpa [a] using e₁.strictMono h
  have hb_strict : StrictMono (fun j ↦ toLex (b j)) :=
    fun _ _ h ↦ by simpa [b] using e₂.strictMono h
  let chainOf (k : Fin p) (l : Fin q) : Fin (p + q - 1) → Fin 2 → ℤ := fun r ↦
    if hr : r.val ≤ l.val then a ⟨0, by omega⟩ + b ⟨r.val, by omega⟩
    else if hr2 : r.val ≤ l.val + k.val then a ⟨r.val - l.val, by omega⟩ + b l
    else if hr3 : r.val ≤ k.val + (q - 1) then a k + b ⟨r.val - k.val, by omega⟩
    else a ⟨r.val - (q - 1), by omega⟩ + b ⟨q - 1, by omega⟩
  have hchain_mem (k : Fin p) (l : Fin q) (r : Fin (p + q - 1)) : chainOf k l r ∈ L := by
    dsimp only [chainOf]; split_ifs <;> exact hsum _ (ha_mem _) _ (hb_mem _)
  have hchain_strict (k : Fin p) (l : Fin q) :
      StrictMono (fun r ↦ toLex (chainOf k l r)) := by
    intro r₁ r₂ hlt
    have hstep (r : Fin (p + q - 1)) (hr : r.val + 1 < p + q - 1) :
        toLex (chainOf k l r) < toLex (chainOf k l ⟨r.val + 1, hr⟩) := by
      dsimp only [chainOf]
      by_cases h1 : r.val + 1 ≤ l.val
      · have h0 : r.val ≤ l.val := by omega
        simp only [h0, h1, ↓reduceDIte, toLex_add]
        exact add_lt_add_right (hb_strict (show (⟨r.val, _⟩ : Fin q) < ⟨r.val + 1, _⟩ by simp)) _
      · by_cases h0 : r.val ≤ l.val
        · have hrl : r.val = l.val := by omega
          by_cases hk0 : k.val = 0
          · have h2 : ¬ (r.val + 1 ≤ l.val + k.val) := by omega
            by_cases h3 : r.val + 1 ≤ k.val + (q - 1)
            · simp only [h0, h1, h2, h3, ↓reduceDIte, toLex_add]
              have hakeq : a ⟨0, by omega⟩ = a k := congrArg a (Fin.ext hk0.symm)
              rw [hakeq]
              exact add_lt_add_right
                (hb_strict (Fin.mk_lt_mk.2 (by omega))) _
            · have hlq : r.val = q - 1 := by omega
              simp only [h0, h1, h2, h3, ↓reduceDIte, toLex_add]
              have hbeq : b ⟨r.val, by omega⟩ = b ⟨q - 1, by omega⟩ := congrArg b (Fin.ext hlq)
              rw [hbeq]
              exact add_lt_add_left
                (ha_strict (Fin.mk_lt_mk.2 (by omega))) _
          · have h2 : r.val + 1 ≤ l.val + k.val := by omega
            simp only [h0, h1, h2, ↓reduceDIte, toLex_add]
            have hbeq : b ⟨r.val, by omega⟩ = b l := congrArg b (Fin.ext hrl)
            rw [hbeq]
            exact add_lt_add_left (ha_strict (Fin.mk_lt_mk.2 (by omega))) _
        · by_cases h2' : r.val + 1 ≤ l.val + k.val
          · have h2 : r.val ≤ l.val + k.val := by omega
            simp only [h0, h1, h2, h2', ↓reduceDIte, toLex_add]
            exact add_lt_add_left (ha_strict (Fin.mk_lt_mk.2 (by omega))) _
          · by_cases h2 : r.val ≤ l.val + k.val
            · have hr2 : r.val = l.val + k.val := by omega
              by_cases h3' : r.val + 1 ≤ k.val + (q - 1)
              · simp only [h0, h1, h2, h2', h3', ↓reduceDIte, toLex_add]
                have haeq : a ⟨r.val - l.val, by omega⟩ = a k :=
                    congrArg a (Fin.ext (by dsimp; omega))
                rw [haeq]
                exact add_lt_add_right
                  (hb_strict (show l < ⟨r.val + 1 - k.val, _⟩ by rw [Fin.lt_def]; dsimp; omega)) _
              · have hlq : l.val = q - 1 := by omega
                simp only [h0, h1, h2, h2', h3', ↓reduceDIte, toLex_add]
                have hbeq : b l = b ⟨q - 1, by omega⟩ := congrArg b (Fin.ext hlq)
                rw [hbeq]
                exact add_lt_add_left (ha_strict (Fin.mk_lt_mk.2 (by omega))) _
            · by_cases h3' : r.val + 1 ≤ k.val + (q - 1)
              · have h3 : r.val ≤ k.val + (q - 1) := by omega
                simp only [h0, h1, h2, h2', h3, h3', ↓reduceDIte, toLex_add]
                exact add_lt_add_right (hb_strict (Fin.mk_lt_mk.2 (by omega))) _
              · by_cases h3 : r.val ≤ k.val + (q - 1)
                · have hr3 : r.val = k.val + (q - 1) := by omega
                  simp only [h0, h1, h2, h2', h3, h3', ↓reduceDIte, toLex_add]
                  have hbeq : b ⟨r.val - k.val, by omega⟩ = b ⟨q - 1, by omega⟩ :=
                    congrArg b (Fin.ext (by dsimp; omega))
                  rw [hbeq]
                  exact add_lt_add_left
                    (ha_strict (show k < ⟨r.val +
                        1 - (q - 1), _⟩ by rw [Fin.lt_def]; dsimp; omega)) _
                · simp only [h0, h1, h2, h2', h3, h3', ↓reduceDIte, toLex_add]
                  exact add_lt_add_left (ha_strict (Fin.mk_lt_mk.2 (by omega))) _
    have hrec : ∀ m : ℕ, ∀ hm : r₁.val + m < p + q - 1, 0 < m →
        toLex (chainOf k l r₁) < toLex (chainOf k l ⟨r₁.val + m, hm⟩) := by
      intro m; induction m with
      | zero => intro _ h0; omega
      | succ m ih =>
        intro hm _
        rcases eq_or_ne m 0 with rfl | hm0
        · exact hstep r₁ hm
        · exact (ih (by omega) (by omega)).trans (hstep ⟨r₁.val + m, by omega⟩ hm)
    have hdiff : 0 < r₂.val - r₁.val := by rw [Fin.lt_def] at hlt; omega
    have hr2_eq : r₂ = ⟨r₁.val + (r₂.val - r₁.val), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hr2_eq]; exact hrec (r₂.val - r₁.val) (by omega) hdiff
  have hle_card : p + q - 1 ≤ L.card := by
    have hinj : Function.Injective (chainOf ⟨0, by omega⟩ ⟨0, by omega⟩) :=
      fun x y hxy ↦ (hchain_strict _ _).injective (congrArg toLex hxy)
    have hsub : Finset.univ.image (chainOf ⟨0, by omega⟩ ⟨0, by omega⟩) ⊆ L := by
      intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hx; exact hchain_mem _ _ r
    calc p + q - 1 = (Finset.univ : Finset (Fin (p + q - 1))).card := by simp
      _ = (Finset.univ.image (chainOf ⟨0, by omega⟩ ⟨0, by omega⟩)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ L.card := Finset.card_le_card hsub
  rcases hle_card.lt_or_eq with hlt | heq_card
  · exact hlt
  · exfalso
    let mkIso (k : Fin p) (l : Fin q) : Fin (p + q - 1) ≃o (L.map emb) :=
      let f : Fin (p + q - 1) → (L.map emb) := fun r ↦
        ⟨toLex (chainOf k l r), Finset.mem_map_of_mem emb (hchain_mem k l r)⟩
      have hf_strict : StrictMono f := fun _ _ h ↦ hchain_strict k l h
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).2
          ⟨hf_strict.injective, by simp [heq_card]⟩
      { toEquiv := Equiv.ofBijective f hf_bij
        map_rel_iff' := @fun _ _ ↦ hf_strict.le_iff_le }
    have hchain_eq (k₁ k₂ : Fin p) (l₁ l₂ : Fin q) (r : Fin (p + q - 1)) :
        chainOf k₁ l₁ r = chainOf k₂ l₂ r := by
      have hid := orderIso_fin_eq_id ((mkIso k₁ l₁).trans (mkIso k₂ l₂).symm) r
      have happ := congrArg (fun x ↦ (mkIso k₂ l₂ x).val) hid
      simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply] at happ
      exact toLex.injective (show toLex (chainOf k₁ l₁ r) = toLex (chainOf k₂ l₂ r) from happ)
    let d : Fin 2 → ℤ := b ⟨1, by omega⟩ - b ⟨0, by omega⟩
    have hb_step (j : ℕ) (hj1 : 1 ≤ j) (hjq : j < q) :
        a ⟨0, by omega⟩ + b ⟨j, hjq⟩ = a ⟨1, by omega⟩ + b ⟨j - 1, by omega⟩ := by
      have heq := hchain_eq ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j, hjq⟩ ⟨j - 1, by omega⟩ ⟨j, by omega⟩
      dsimp only [chainOf] at heq
      have h1 : j ≤ j := le_rfl
      have h2 : ¬ (j ≤ j - 1) := by omega
      have h3 : j ≤ j - 1 + 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte] at heq
      have hidx : (⟨j - (j - 1), by omega⟩ : Fin p) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hidx] at heq
    have ha1_sub : a ⟨1, by omega⟩ - a ⟨0, by omega⟩ = d := by
      have h1 := hb_step 1 le_rfl (by omega)
      have h0eq : (⟨1 - 1, by omega⟩ : Fin q) = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [h0eq] at h1
      dsimp only [d]; ext t
      have ht := congrFun h1 t; simp only [Pi.add_apply, Pi.sub_apply] at ht ⊢; omega
    have hb_arith (j : ℕ) (hjq : j < q) : b ⟨j, hjq⟩ = b ⟨0, by omega⟩ + (j : ℤ) • d := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := hb_step (j + 1) (by omega) hjq
        have hprev := ih (by omega)
        have hsub0 : (⟨j + 1 - 1, by omega⟩ : Fin q) = ⟨j, by omega⟩ := rfl
        rw [hsub0] at hstep
        ext t
        have hs := congrFun hstep t; have hp := congrFun hprev t; have ha := congrFun ha1_sub t
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
          Nat.cast_one] at hs hp ha ⊢
        linarith
    have ha_step (i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
        a ⟨i, hip⟩ + b ⟨0, by omega⟩ = a ⟨i - 1, by omega⟩ + b ⟨1, by omega⟩ := by
      have heq := hchain_eq ⟨i, hip⟩ ⟨i - 1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨i, by omega⟩
      dsimp only [chainOf] at heq
      have h0 : ¬ (i ≤ 0) := by omega
      have h0i : i ≤ 0 + i := by omega
      simp only [h0, h0i, ↓reduceDIte] at heq
      have hidx : (⟨i - 0, by omega⟩ : Fin p) = ⟨i, hip⟩ := rfl
      rw [hidx] at heq
      by_cases hi_eq : i = 1
      · subst hi_eq; simp only [le_refl, ↓reduceDIte] at heq; exact heq
      · have h1 : ¬ (i ≤ 1) := by omega
        have h2 : i ≤ 1 + (i - 1) := by omega
        simp only [h1, h2, ↓reduceDIte] at heq
        exact heq
    have ha_arith (i : ℕ) (hip : i < p) : a ⟨i, hip⟩ = a ⟨0, by omega⟩ + (i : ℤ) • d := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hstep := ha_step (i + 1) (by omega) hip
        have hprev := ih (by omega)
        have hsub0 : (⟨i + 1 - 1, by omega⟩ : Fin p) = ⟨i, by omega⟩ := rfl
        rw [hsub0] at hstep
        ext t
        have hs := congrFun hstep t; have hp := congrFun hprev t
        have hd : d t = b ⟨1, by omega⟩ t - b ⟨0, by omega⟩ t := rfl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
          Nat.cast_one] at hs hp ⊢
        linarith
    have hL_line (m : Fin 2 → ℤ) (hm : m ∈ L) :
        ∃ k : ℤ, m = a ⟨0, by omega⟩ + b ⟨0, by omega⟩ + k • d := by
      obtain ⟨r, hr⟩ := (mkIso ⟨0, by omega⟩ ⟨0, by omega⟩).surjective
        ⟨toLex m, Finset.mem_map_of_mem emb hm⟩
      have hmr : chainOf ⟨0, by omega⟩ ⟨0, by omega⟩ r = m :=
        toLex.injective (show toLex (chainOf ⟨0, by omega⟩ ⟨0, by omega⟩ r) = toLex m from
          congrArg Subtype.val hr)
      rw [← hmr]; dsimp only [chainOf]
      by_cases h1 : r.val ≤ 0
      · simp only [h1, ↓reduceDIte]
        refine ⟨r.val, ?_⟩; rw [hb_arith r.val (by omega)]; abel
      · by_cases h3 : r.val ≤ 0 + (q - 1)
        · simp only [h1, h3, ↓reduceDIte]
          refine ⟨r.val, ?_⟩
          have hr0 : (⟨r.val - 0, by omega⟩ : Fin q) = ⟨r.val, by omega⟩ := rfl
          rw [hr0, hb_arith r.val (by omega)]; abel
        · simp only [h1, h3, ↓reduceDIte]
          refine ⟨((r.val - (q - 1) : ℕ) : ℤ) + ((q - 1 : ℕ) : ℤ), ?_⟩
          rw [ha_arith (r.val - (q - 1)) (by omega), hb_arith (q - 1) (by omega), add_smul]; abel
    obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, hdet⟩ := hnc
    obtain ⟨k₀, rfl⟩ := hL_line p₀ hp₀
    obtain ⟨k₁, rfl⟩ := hL_line p₁ hp₁
    obtain ⟨k₂, rfl⟩ := hL_line p₂ hp₂
    apply hdet
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### 4. Bilinear Multiplication Annihilator & Generic Irreducibility -/

private def boundedSumFinsetIrr : (n d : ℕ) → Finset (Fin n → ℕ)
  | 0, 0 => {Fin.elim0}
  | 0, _ + 1 => ∅
  | n + 1, d => (Finset.range (d + 1)).biUnion fun k ↦
      (boundedSumFinsetIrr n (d - k)).image (Fin.cons (α := fun _ ↦ ℕ) k)

private lemma mem_boundedSumFinsetIrr {n d : ℕ} {f : Fin n → ℕ} :
    f ∈ boundedSumFinsetIrr n d ↔ ∑ i : Fin n, f i = d := by
  induction n generalizing d with
  | zero => cases d <;> simp [boundedSumFinsetIrr, Subsingleton.elim f Fin.elim0]
  | succ n ih =>
    simp only [boundedSumFinsetIrr, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    refine ⟨fun ⟨k, hk, g, hg, hfg⟩ ↦ ?_, fun hf ↦ ?_⟩
    · subst hfg; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    · have hsucc := Fin.sum_univ_succ f
      refine ⟨f 0, by omega, fun i ↦ f i.succ, by dsimp only; omega, ?_⟩
      ext i; cases i using Fin.cases <;> simp

private lemma sum_range_add_choose_irr (m d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (j + m).choose m = (d + m + 1).choose (m + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, show d + 1 + m = d + m + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (d + m + 1) m).symm

private lemma card_boundedSumFinsetIrr (m d : ℕ) :
    (boundedSumFinsetIrr (m + 1) d).card = (d + m).choose m := by
  induction m generalizing d with
  | zero =>
    rw [show boundedSumFinsetIrr 1 d = {![d]} by
      ext f; rw [mem_boundedSumFinsetIrr, Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by subst h; rfl⟩]; simp
  | succ m ih =>
    have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
        (fun k ↦ (boundedSumFinsetIrr (m + 1) (d - k)).image
          (Fin.cons (α := fun _ ↦ ℕ) k)) := fun k₁ _ k₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro f hf1 hf2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hf1; obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hf2
      exact hne (by simpa using congrFun h2.symm 0)
    rw [boundedSumFinsetIrr, Finset.card_biUnion hdisj]
    have hcard (k : ℕ) : ((boundedSumFinsetIrr (m + 1) (d - k)).image
        (Fin.cons (α := fun _ ↦ ℕ) k)).card = (d - k + m).choose m := by
      rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ by ext i; simpa using congrFun h i.succ), ih]
    simp_rw [hcard]
    rw [show ∑ k ∈ Finset.range (d + 1), (d - k + m).choose m =
        ∑ j ∈ Finset.range (d + 1), (j + m).choose m by
      simpa only [Nat.add_sub_cancel_right] using
        Finset.sum_range_reflect (fun j ↦ (j + m).choose m) (d + 1),
      sum_range_add_choose_irr, show d + m + 1 = d + (m + 1) by omega]

private lemma choose_le_pow (d k : ℕ) : (d + k).choose k ≤ (d + k) ^ k := by
  have h1 : (d + k).choose k * k.factorial = (d + k).descFactorial k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : (d + k).descFactorial k ≤ (d + k) ^ k := Nat.descFactorial_le_pow (d + k) k
  have h3 : (d + k).choose k ≤ (d + k).choose k * k.factorial :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
  exact h3.trans (h1.le.trans h2)

private lemma descFactorial_mono_left {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) ih

private lemma pow_le_choose_mul_factorial (d N : ℕ) :
    d ^ N ≤ (d + N).choose N * N.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Nat.descFactorial_succ]
    have h1 : (d + N).descFactorial N ≤ (d + (N + 1)).descFactorial N :=
      descFactorial_mono_left (by omega) N
    have h2 : d ≤ d + (N + 1) - N := by omega
    calc d ^ N * d ≤ (d + N).descFactorial N * d := Nat.mul_le_mul_right d ih
      _ ≤ (d + (N + 1)).descFactorial N * (d + (N + 1) - N) := Nat.mul_le_mul h1 h2
      _ = (d + (N + 1) - N) * (d + (N + 1)).descFactorial N := mul_comm _ _

private lemma exists_deg_choose_mul_lt {p' q n : ℕ} (hq : 2 ≤ q) (hlt : p' + q < n) :
    ∃ d : ℕ, (d + p').choose p' * (d + (q - 1)).choose (q - 1) < (d + (n - 1)).choose (n - 1) := by
  set K := p' + (q - 1)
  set N := n - 1
  have hKN : K + 1 ≤ N := by omega
  let d : ℕ := N.factorial * 2 ^ K + N + 1
  have hd_ge_N : N ≤ d := by omega
  have hd_pos : 1 ≤ d := by omega
  refine ⟨d, ?_⟩
  have h1 : (d + p').choose p' ≤ (2 * d) ^ p' :=
    (choose_le_pow d p').trans (Nat.pow_le_pow_left (by omega) p')
  have h2 : (d + (q - 1)).choose (q - 1) ≤ (2 * d) ^ (q - 1) :=
    (choose_le_pow d (q - 1)).trans (Nat.pow_le_pow_left (by omega) (q - 1))
  have hlhs : (d + p').choose p' * (d + (q - 1)).choose (q - 1) ≤ 2 ^ K * d ^ K := by
    calc (d + p').choose p' * (d + (q - 1)).choose (q - 1)
        ≤ (2 * d) ^ p' * (2 * d) ^ (q - 1) := Nat.mul_le_mul h1 h2
      _ = (2 * d) ^ K := (pow_add (2 * d) p' (q - 1)).symm
      _ = 2 ^ K * d ^ K := mul_pow 2 d K
  have hstrict : ((d + p').choose p' * (d + (q - 1)).choose (q - 1)) * N.factorial <
      (d + N).choose N * N.factorial := calc
    _ ≤ (2 ^ K * d ^ K) * N.factorial := Nat.mul_le_mul_right _ hlhs
    _ = (N.factorial * 2 ^ K) * d ^ K := by ring
    _ < d * d ^ K := Nat.mul_lt_mul_of_pos_right (by dsimp [d]; omega) (Nat.pow_pos hd_pos)
    _ = d ^ (K + 1) := by rw [pow_succ']
    _ ≤ d ^ N := Nat.pow_le_pow_right hd_pos hKN
    _ ≤ (d + N).choose N * N.factorial := pow_le_choose_mul_factorial d N
  exact Nat.lt_of_mul_lt_mul_right hstrict

private lemma isHomogeneous_rename_irr {σ τ : Type*} (f : σ → τ) {p : MvPolynomial σ ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) : (rename f p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]; refine IsHomogeneous.sum _ _ d fun s hs ↦ ?_
  rw [rename_monomial]; refine isHomogeneous_monomial (R := ℂ) (p.coeff s) ?_
  change (Finsupp.mapDomain f s).sum (fun _ c ↦ c) = d
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simpa [Finsupp.weight_apply] using hp (mem_support_iff.1 hs)

private lemma exists_bilinear_annihilator {L A₁ A₂ : Finset (Fin 2 → ℤ)}
    (h0A₁ : (0 : Fin 2 → ℤ) ∈ A₁) (hA₁ : 2 ≤ A₁.card) (hA₂ : 2 ≤ A₂.card)
    (hcard : A₁.card + A₂.card - 1 < L.card) :
    ∃ (Δ : MvPolynomial L ℂ) (d : ℕ), Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧
      ∀ (g h : AddMonoidAlgebra ℂ (Fin 2 → ℤ)),
        laurentSupport g = A₁ → laurentSupport h = A₂ → g.coeff 0 = 1 →
        ∀ c : L → ℂ, (∑ m : L, AddMonoidAlgebra.single m.val (c m)) = g * h →
          aeval c Δ = 0 := by
  classical
  set A₁' : Finset (Fin 2 → ℤ) := A₁.erase 0
  have hA₁'_card : A₁'.card = A₁.card - 1 := Finset.card_erase_of_mem h0A₁
  set p' := A₁'.card
  set q := A₂.card
  set n := L.card
  have hlt : p' + q < n := by omega
  have hL_pos : 1 ≤ n := by omega
  obtain ⟨d, hd_lt⟩ := exists_deg_choose_mul_lt hA₂ hlt
  let eL : Fin n ≃ L := (Fintype.equivFinOfCardEq (by simp [n])).symm
  let e₁ : Fin p' ≃ A₁' := (Fintype.equivFinOfCardEq (by simp [p'])).symm
  let e₂ : Fin q ≃ A₂ := (Fintype.equivFinOfCardEq (by simp [q])).symm
  let gVar (a : Fin 2 → ℤ) : MvPolynomial (Fin p' ⊕ Fin q) ℂ :=
    if ha : a = 0 then 1
    else if ha' : a ∈ A₁' then X (Sum.inl (e₁.symm ⟨a, ha'⟩))
    else 0
  let hVar (b : Fin 2 → ℤ) : MvPolynomial (Fin p' ⊕ Fin q) ℂ :=
    if hb : b ∈ A₂ then X (Sum.inr (e₂.symm ⟨b, hb⟩)) else 0
  let Ψ_img (i : Fin n) : MvPolynomial (Fin p' ⊕ Fin q) ℂ :=
    ∑ a ∈ A₁, ∑ b ∈ A₂, if a + b = (eL i).val then gVar a * hVar b else 0
  let Ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin p' ⊕ Fin q) ℂ := aeval Ψ_img
  -- Every monomial in `Ψ (X i)` has degree `≤ 1` on `Sum.inl` and degree `= 1` on `Sum.inr`.
  let degBd (d' : ℕ) (P : MvPolynomial (Fin p' ⊕ Fin q) ℂ) : Prop :=
    ∀ s ∈ P.support, (∑ x : Fin p', s (Sum.inl x)) ≤ d' ∧ (∑ y : Fin q, s (Sum.inr y)) = d'
  have hdeg_add : ∀ {d' P Q}, degBd d' P → degBd d' Q → degBd d' (P + Q) := fun hP hQ s hs ↦
    (Finset.mem_union.1 (support_add hs)).elim (hP s) (hQ s)
  have hdeg_sum : ∀ {ι' : Type} (t : Finset ι') (f : ι' → MvPolynomial (Fin p' ⊕ Fin q) ℂ) {d'},
      (∀ x ∈ t, degBd d' (f x)) → degBd d' (∑ x ∈ t, f x) := by
    intro ι' t f d' hf
    induction t using Finset.induction_on with
    | empty => intro s hs; simp at hs
    | insert x t hxt ih =>
      rw [Finset.sum_insert hxt]
      exact hdeg_add (hf x (Finset.mem_insert_self x t))
        (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))
  have hdeg_mul : ∀ {d₁ d₂ P Q}, degBd d₁ P → degBd d₂ Q → degBd (d₁ + d₂) (P * Q) := by
    intro d₁ d₂ P Q hP hQ s hs
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.1 (support_mul P Q hs)
    obtain ⟨ha1, hb1⟩ := hP s₁ hs₁; obtain ⟨ha2, hb2⟩ := hQ s₂ hs₂
    refine ⟨?_, ?_⟩
    · simp only [add_apply, Finset.sum_add_distrib]; omega
    · simp only [add_apply, Finset.sum_add_distrib]; omega
  have hdeg_one : degBd 0 (1 : MvPolynomial (Fin p' ⊕ Fin q) ℂ) := by
    intro s hs; rw [show (1 : MvPolynomial _ ℂ) = monomial 0 1 from rfl] at hs
    have hs0 : s = 0 := Finset.mem_singleton.1 (support_monomial_subset hs)
    subst hs0; simp
  have hdeg_pow : ∀ {d₁ P} (k : ℕ), degBd d₁ P → degBd (k * d₁) (P ^ k) := by
    intro d₁ P k hP
    induction k with
    | zero => simpa using hdeg_one
    | succ k ih =>
      rw [pow_succ, show (k + 1) * d₁ = k * d₁ + d₁ by ring]
      exact hdeg_mul ih hP
  have hdeg_img (i : Fin n) : degBd 1 (Ψ_img i) := by
    dsimp only [Ψ_img]
    refine hdeg_sum A₁ _ fun a _ ↦ hdeg_sum A₂ _ fun b hb ↦ ?_
    split_ifs with heq
    · dsimp only [gVar, hVar]; simp only [hb, ↓reduceDIte]
      split_ifs with ha0 ha'
      · intro s hs; rw [one_mul, X] at hs
        have hseq : s = Finsupp.single (Sum.inr (e₂.symm ⟨b, hb⟩)) 1 :=
          Finset.mem_singleton.1 (support_monomial_subset hs)
        subst hseq; simp [Finsupp.single_apply]
      · intro s hs
        rw [X, X, monomial_mul_monomial, one_mul] at hs
        have hseq : s = Finsupp.single (Sum.inl (e₁.symm ⟨a, ha'⟩)) 1 +
            Finsupp.single (Sum.inr (e₂.symm ⟨b, hb⟩)) 1 :=
          Finset.mem_singleton.1 (support_monomial_subset hs)
        subst hseq; simp [Finsupp.single_apply]
      · intro s hs; simp at hs
    · intro s hs; simp at hs
  let E_src := boundedSumFinsetIrr n d
  let E_tgt := boundedSumFinsetIrr (p' + 1) d ×ˢ boundedSumFinsetIrr q d
  have hcard_lt : E_tgt.card < E_src.card := by
    rw [Finset.card_product, card_boundedSumFinsetIrr p' d]
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hq_card : (boundedSumFinsetIrr q d).card = (d + (q - 1)).choose (q - 1) := by
      rw [hq', card_boundedSumFinsetIrr]; simp
    have hn_card : (boundedSumFinsetIrr n d).card = (d + (n - 1)).choose (n - 1) := by
      rw [hn', card_boundedSumFinsetIrr]; simp
    rw [hq_card, hn_card]; exact hd_lt
  let toFinsupp (e : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm e
  let T : (E_src → ℂ) →ₗ[ℂ] (E_tgt → ℂ) :=
    { toFun := fun v t ↦
        (Ψ (∑ e : E_src, monomial (toFinsupp e.val) (v e))).coeff
          (Finsupp.equivFunOnFinite.symm fun z ↦ match z with
            | Sum.inl x => t.val.1 x.succ
            | Sum.inr y => t.val.2 y)
      map_add' := fun v w ↦ by
        ext t
        have hsum : (∑ e : E_src, monomial (toFinsupp e.val) ((v + w) e)) =
            (∑ e : E_src, monomial (toFinsupp e.val) (v e)) +
            (∑ e : E_src, monomial (toFinsupp e.val) (w e)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          ext s; simp only [coeff_monomial, Pi.add_apply, AddMonoidAlgebra.coeff_add,
            add_apply]
          split_ifs <;> simp
        rw [hsum, map_add, AddMonoidAlgebra.coeff_add]; rfl
      map_smul' := fun r v ↦ by
        ext t
        have hsum : (∑ e : E_src, monomial (toFinsupp e.val) ((r • v) e)) =
            r • (∑ e : E_src, monomial (toFinsupp e.val) (v e)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          ext s; simp only [coeff_monomial, Pi.smul_apply, smul_eq_mul,
            AddMonoidAlgebra.coeff_smul, smul_apply]
          split_ifs <;> simp
        rw [hsum, map_smul, AddMonoidAlgebra.coeff_smul]; rfl }
  have hfin_lt : Module.finrank ℂ (E_tgt → ℂ) < Module.finrank ℂ (E_src → ℂ) := by
    simpa [Module.finrank_pi_fintype] using hcard_lt
  obtain ⟨v, hv_ker, hv_ne⟩ : ∃ v : E_src → ℂ, v ∈ LinearMap.ker T ∧ v ≠ 0 := by
    by_contra h; push Not at h
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 h)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).not_gt hfin_lt
  let Δ₀ : MvPolynomial (Fin n) ℂ := ∑ e : E_src, monomial (toFinsupp e.val) (v e)
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : E_src, v e₀ ≠ 0 := by by_contra! h; exact hv_ne (funext h)
    intro h0; apply he₀
    have hc := congrArg (fun P : MvPolynomial (Fin n) ℂ ↦ P.coeff (toFinsupp e₀.val)) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_sum] at hc
    rw [Finset.sum_eq_single e₀] at hc
    · simpa using hc
    · intro e _ hne
      have : toFinsupp e₀.val ≠ toFinsupp e.val := fun h ↦
        hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h.symm))
      simp [coeff_monomial, this]
    · intro hnot; exact absurd (Finset.mem_univ e₀) hnot
  have hΔ₀_hom : Δ₀.IsHomogeneous d := by
    refine IsHomogeneous.sum _ _ d fun e _ ↦ isHomogeneous_monomial (R := ℂ) (v e) ?_
    change (toFinsupp e.val).sum (fun _ c ↦ c) = d
    simpa [Finsupp.sum_fintype, toFinsupp] using mem_boundedSumFinsetIrr.1 e.property
  have hΨ_deg : degBd d (Ψ Δ₀) := by
    dsimp only [Δ₀]; rw [map_sum]
    refine hdeg_sum Finset.univ _ fun e _ ↦ ?_
    have hmon : monomial (toFinsupp e.val) (v e) =
        C (v e) * ∏ i : Fin n, X i ^ e.val i := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
    rw [hmon, map_mul, algHom_C, map_prod]
    have hC_deg : degBd 0 (C (v e)) := fun s hs ↦ by
      have hs0 : s = 0 := Finset.mem_singleton.1 (support_monomial_subset hs)
      subst hs0; simp
    have hprod_deg : ∀ (s : Finset (Fin n)), degBd (∑ i ∈ s, e.val i) (∏ i ∈ s, Ψ
        (X i ^ e.val i)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using hdeg_one
      | insert i s his ih =>
        rw [Finset.sum_insert his, Finset.prod_insert his]
        have hi : degBd (e.val i) (Ψ (X i ^ e.val i)) := by
          rw [map_pow, aeval_X]; simpa using hdeg_pow (e.val i) (hdeg_img i)
        exact hdeg_mul hi ih
    have hsum_e : ∑ i : Fin n, e.val i = d := mem_boundedSumFinsetIrr.1 e.property
    have hprod := hprod_deg Finset.univ
    rw [hsum_e] at hprod
    simpa using hdeg_mul hC_deg hprod
  have hΨΔ₀ : Ψ Δ₀ = 0 := by
    ext s; rw [AddMonoidAlgebra.coeff_zero]; by_contra hsne
    have hsmem : s ∈ (Ψ Δ₀).support := mem_support_iff.2 hsne
    obtain ⟨h1, h2⟩ := hΨ_deg s hsmem
    let f₁ : Fin (p' + 1) → ℕ := Fin.cons (d - ∑ x : Fin p', s (Sum.inl x))
      (fun x ↦ s (Sum.inl x))
    let f₂ : Fin q → ℕ := fun y ↦ s (Sum.inr y)
    have hf₁ : f₁ ∈ boundedSumFinsetIrr (p' + 1) d := by
      rw [mem_boundedSumFinsetIrr, Fin.sum_univ_succ]
      simp only [f₁, Fin.cons_zero, Fin.cons_succ]; omega
    have hf₂ : f₂ ∈ boundedSumFinsetIrr q d := by
      rw [mem_boundedSumFinsetIrr]; exact h2
    have ht_zero := congrFun (LinearMap.mem_ker.1 hv_ker)
      ⟨(f₁, f₂), Finset.mem_product.2 ⟨hf₁, hf₂⟩⟩
    have hs_eq : (Finsupp.equivFunOnFinite.symm fun z : Fin p' ⊕ Fin q ↦ match z with
        | Sum.inl x => f₁ x.succ | Sum.inr y => f₂ y) = s := by
      ext z; cases z with
      | inl x => simp [f₁]
      | inr y => simp [f₂]
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk] at ht_zero
    rw [hs_eq] at ht_zero
    exact hsne ht_zero
  refine ⟨rename eL Δ₀, d, fun h0 ↦ hΔ₀_ne (rename_injective eL eL.injective (by simp [h0])),
    isHomogeneous_rename_irr eL hΔ₀_hom, fun g h hg hh hg0 c hgh ↦ ?_⟩
  let vals : Fin p' ⊕ Fin q → ℂ := fun z ↦ match z with
    | Sum.inl x => g.coeff (e₁ x).val
    | Sum.inr y => h.coeff (e₂ y).val
  have hcomp : (aeval vals).comp Ψ = aeval (c ∘ eL) := by
    apply algHom_ext; intro i
    simp only [AlgHom.comp_apply, Ψ, aeval_X, Function.comp_apply, Ψ_img, map_sum]
    have hci : c (eL i) = (g * h).coeff (eL i).val := by
      have hcoef := congrArg (fun f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ↦ f.coeff (eL i).val) hgh
      rw [coeff_finset_sum_irr, Finset.sum_eq_single (eL i)] at hcoef
      · simpa using hcoef
      · intro m _ hne; simp [show m.val ≠ (eL i).val from fun heq ↦ hne (Subtype.ext heq)]
      · intro hnot; exact absurd (Finset.mem_univ (eL i)) hnot
    rw [hci, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    have hsupp_g : g.coeff.support = A₁ := by
      rw [← hg]; ext m; simp [mem_laurentSupport_iff]
    have hsupp_h : h.coeff.support = A₂ := by
      rw [← hh]; ext m; simp [mem_laurentSupport_iff]
    rw [hsupp_g]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finsupp.sum, hsupp_h]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    split_ifs with heq
    · rw [map_mul]; dsimp only [hVar]; simp only [hb, ↓reduceDIte, aeval_X, vals,
        Equiv.apply_symm_apply]
      congr 1; dsimp only [gVar]
      by_cases ha0 : a = 0
      · subst ha0; simp [hg0]
      · have ha' : a ∈ A₁' := Finset.mem_erase.2 ⟨ha0, ha⟩
        simp [ha0, ha']
    · simp
  rw [aeval_rename, ← DFunLike.congr_fun hcomp Δ₀, AlgHom.comp_apply, hΨΔ₀, map_zero]

/-- **Generic Irreducibility for Planar Lattice Polygons**: for any finite $S \subset \mathbb{Z}^2$
whose Newton polygon $P = \mathrm{conv}(i_2(S))$ has nonempty interior and finite half-space
presentation $(u, b)$, there exists a nonzero homogeneous polynomial
$\Delta \in \mathbb{C}[X_m : m \in L]$ (where $L = P \cap \mathbb{Z}^2$) such that every
coefficient tuple $c : L \to \mathbb{C}$ with $\Delta(c) \neq 0$ yields an irreducible Laurent
polynomial $\sum_{m \in L} c(m) \chi^m \in \mathbb{C}[\mathbb{Z}^2]$. -/
theorem exists_irreducibility_poly
    (S : Finset (Fin 2 → ℤ)) (hInt : (interior (newtonPolygonHull S)).Nonempty)
    (L : Finset (Fin 2 → ℤ)) (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S)
    {ι : Type*} (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hPoly : ∀ x : Fin 2 → ℝ, x ∈ newtonPolygonHull S ↔
      ∀ j : ι, b j ≤ x 0 * (u j 0 : ℝ) + x 1 * (u j 1 : ℝ)) :
    ∃ (Δ : MvPolynomial L ℂ) (d : ℕ), Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧
      ∀ c : L → ℂ, aeval c Δ ≠ 0 →
        Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m)) := by
  classical
  have hnc := exists_noncollinear_triple_of_interior_nonempty hInt hL
  have ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, hdet012⟩ := hnc
  have h01 : p₀ ≠ p₁ := fun h ↦ hdet012 (by subst h; ring)
  let L_diff : Finset (Fin 2 → ℤ) := (L ×ˢ L).image (fun p ↦ p.1 - p.2)
  let Pairs : Finset (Finset (Fin 2 → ℤ) × Finset (Fin 2 → ℤ)) :=
    (L_diff.powerset ×ˢ L.powerset).filter fun P ↦
      (0 : Fin 2 → ℤ) ∈ P.1 ∧ 2 ≤ P.1.card ∧ 2 ≤ P.2.card ∧
      ∀ a ∈ P.1, ∀ b' ∈ P.2, a + b' ∈ L
  have hPair_lt (P : {P // P ∈ Pairs}) : P.val.1.card + P.val.2.card - 1 < L.card := by
    have hP := (Finset.mem_filter.1 P.property).2
    exact card_add_sub_one_lt_of_not_collinear hP.2.1 hP.2.2.1 hP.2.2.2 hnc
  choose Δ_p d_p hΔp_ne hΔp_hom hΔp_prop using fun P : {P // P ∈ Pairs} ↦
    exists_bilinear_annihilator (L := L) (A₁ := P.val.1) (A₂ := P.val.2)
      (Finset.mem_filter.1 P.property).2.1 (Finset.mem_filter.1 P.property).2.2.1
      (Finset.mem_filter.1 P.property).2.2.2.1 (hPair_lt P)
  let Δ_nonunit : MvPolynomial L ℂ := X ⟨p₀, hp₀⟩ * X ⟨p₁, hp₁⟩
  let Δ : MvPolynomial L ℂ := Δ_nonunit * ∏ P : {P // P ∈ Pairs}, Δ_p P
  refine ⟨Δ, 2 + ∑ P : {P // P ∈ Pairs}, d_p P, ?_, ?_, fun c hc ↦ ?_⟩
  · exact mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
      (Finset.prod_ne_zero_iff.2 fun P _ ↦ hΔp_ne P)
  · exact ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).mul
      (IsHomogeneous.prod _ _ _ fun P _ ↦ hΔp_hom P)
  · set f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    have hf_coeff (m : Fin 2 → ℤ) : f.coeff m = if hm : m ∈ L then c ⟨m, hm⟩ else 0 := by
      rw [coeff_finset_sum_irr]; split_ifs with hm
      · rw [Finset.sum_eq_single (⟨m, hm⟩ : L)]
        · simp
        · intro x _ hne; simp [show x.val ≠ m from fun h ↦ hne (Subtype.ext h)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · exact Finset.sum_eq_zero fun x _ ↦ by simp [show x.val ≠ m from fun h ↦ hm (h ▸ x.property)]
    have hf_supp : laurentSupport f ⊆ L := fun m hm ↦ by
      rw [mem_laurentSupport_iff, hf_coeff] at hm; split_ifs at hm with hL'
      · exact hL'
      · exact absurd rfl hm
    have hc0 : c ⟨p₀, hp₀⟩ ≠ 0 := fun h0 ↦ hc (by simp [Δ, Δ_nonunit, h0])
    have hc1 : c ⟨p₁, hp₁⟩ ≠ 0 := fun h0 ↦ hc (by simp [Δ, Δ_nonunit, h0])
    have hf_ne0 : f ≠ 0 := fun h0 ↦ hc0 (by
      have := congrArg (fun x : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ↦ x.coeff p₀) h0
      simpa [hf_coeff, hp₀] using this)
    have hf_not_unit : ¬ IsUnit f := by
      rw [isUnit_laurent_iff_card_eq_one hf_ne0]
      have hp0_mem : p₀ ∈ laurentSupport f := by
        rw [mem_laurentSupport_iff, hf_coeff]; simp [hp₀, hc0]
      have hp1_mem : p₁ ∈ laurentSupport f := by
        rw [mem_laurentSupport_iff, hf_coeff]; simp [hp₁, hc1]
      have hge2 : 2 ≤ (laurentSupport f).card := by
        have hsub : ({p₀, p₁} : Finset (Fin 2 → ℤ)) ⊆ laurentSupport f := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hp0_mem
          · exact (Finset.mem_singleton.1 hx) ▸ hp1_mem
        calc 2 = ({p₀, p₁} : Finset (Fin 2 → ℤ)).card := (Finset.card_pair h01).symm
          _ ≤ (laurentSupport f).card := Finset.card_le_card hsub
      omega
    refine ⟨hf_not_unit, fun g h hgh ↦ ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨hg_nu, hh_nu⟩ := hboth
    have hg_ne0 : g ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hgh, h0, zero_mul])
    have hh_ne0 : h ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hgh, h0, mul_zero])
    have hg_card : 2 ≤ (laurentSupport g).card := by
      have hpos : 1 ≤ (laurentSupport g).card :=
        Finset.one_le_card.2 (laurentSupport_nonempty_of_ne_zero hg_ne0)
      have hne1 : (laurentSupport g).card ≠ 1 :=
        mt (isUnit_laurent_iff_card_eq_one hg_ne0).2 hg_nu
      omega
    have hh_card : 2 ≤ (laurentSupport h).card := by
      have hpos : 1 ≤ (laurentSupport h).card :=
        Finset.one_le_card.2 (laurentSupport_nonempty_of_ne_zero hh_ne0)
      have hne1 : (laurentSupport h).card ≠ 1 :=
        mt (isUnit_laurent_iff_card_eq_one hh_ne0).2 hh_nu
      omega
    obtain ⟨a₀, ha₀⟩ := laurentSupport_nonempty_of_ne_zero hg_ne0
    have hga₀ : g.coeff a₀ ≠ 0 := (mem_laurentSupport_iff g a₀).1 ha₀
    let g' : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
      AddMonoidAlgebra.single (-a₀) (g.coeff a₀)⁻¹ * g
    let h' : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
      AddMonoidAlgebra.single a₀ (g.coeff a₀) * h
    have hmul' : f = g' * h' := by
      dsimp only [g', h']
      calc f = g * h := hgh
        _ = (AddMonoidAlgebra.single (-a₀) (g.coeff a₀)⁻¹ *
              AddMonoidAlgebra.single a₀ (g.coeff a₀)) * (g * h) := by
          rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, inv_mul_cancel₀ hga₀,
            ← AddMonoidAlgebra.one_def, one_mul]
        _ = (AddMonoidAlgebra.single (-a₀) (g.coeff a₀)⁻¹ * g) *
              (AddMonoidAlgebra.single a₀ (g.coeff a₀) * h) := by ring
    have hsingle_coeff (t : Fin 2 → ℤ) (α : ℂ) (r : AddMonoidAlgebra ℂ (Fin 2 → ℤ))
        (m : Fin 2 → ℤ) : (AddMonoidAlgebra.single t α * r).coeff m = α * r.coeff (m - t) := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      by_cases hα : α = 0
      · subst hα; simp
      · have hseq : (AddMonoidAlgebra.single t α).coeff.support = {t} := by
          ext x; simp [AddMonoidAlgebra.coeff_single, hα, eq_comm]
        rw [hseq, Finset.sum_singleton, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
          Finsupp.sum]
        by_cases hmt : m - t ∈ r.coeff.support
        · rw [Finset.sum_eq_single (m - t)]
          · simp
          · intro b' _ hne
            simp [show t + b' ≠ m from fun heq ↦ hne (by
              ext i; have := congrFun heq i; simp at this ⊢; omega)]
          · intro hnot; exact absurd hmt hnot
        · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.1 hmt, mul_zero]
          intro b' hb'; simp [show t + b' ≠ m from fun heq ↦ hmt (by
            have : b' = m - t := by ext i; have := congrFun heq i; simp at this ⊢; omega
            exact this ▸ hb')]
    have hg'_0 : g'.coeff 0 = 1 := by
      rw [hsingle_coeff]; simp [inv_mul_cancel₀ hga₀]
    have hg'_supp : laurentSupport g' = (laurentSupport g).image (· - a₀) := by
      ext m; rw [mem_laurentSupport_iff, Finset.mem_image, hsingle_coeff]
      simp only [ne_eq, mul_eq_zero, inv_eq_zero, hga₀, false_or, mem_laurentSupport_iff]
      refine ⟨fun hm ↦ ⟨m + a₀, by simpa using hm, by abel⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; simpa using hx
    have hh'_supp : laurentSupport h' = (laurentSupport h).image (· + a₀) := by
      ext m; rw [mem_laurentSupport_iff, Finset.mem_image, hsingle_coeff]
      simp only [ne_eq, mul_eq_zero, hga₀, false_or, mem_laurentSupport_iff]
      refine ⟨fun hm ↦ ⟨m - a₀, hm, by abel⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; simpa using hx
    have h0_mem : (0 : Fin 2 → ℤ) ∈ laurentSupport g' := by
      rw [mem_laurentSupport_iff, hg'_0]; exact one_ne_zero
    have hg'_card : 2 ≤ (laurentSupport g').card := by
      rw [hg'_supp, Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.1 h)]; exact hg_card
    have hh'_card : 2 ≤ (laurentSupport h').card := by
      rw [hh'_supp, Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)]
      exact hh_card
    have hsum_L : ∀ a ∈ laurentSupport g', ∀ b' ∈ laurentSupport h', a + b' ∈ L :=
      fun a ha b' hb' ↦ add_mem_newtonPolygonHull_of_mul hL u b hPoly (hmul' ▸ hf_supp) ha hb'
    have hh'_sub_L : laurentSupport h' ⊆ L := fun b' hb' ↦ by
      simpa using hsum_L 0 h0_mem b' hb'
    obtain ⟨b₀, hb₀⟩ : (laurentSupport h').Nonempty := Finset.card_pos.1 (by omega)
    have hg'_sub_diff : laurentSupport g' ⊆ L_diff := fun a ha ↦
      Finset.mem_image.2 ⟨(a + b₀, b₀), Finset.mem_product.2 ⟨hsum_L a ha b₀ hb₀, hh'_sub_L hb₀⟩,
        by ext i; simp⟩
    have hP_mem : (laurentSupport g', laurentSupport h') ∈ Pairs :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_powerset.2 hg'_sub_diff, Finset.mem_powerset.2 hh'_sub_L⟩,
        h0_mem, hg'_card, hh'_card, hsum_L⟩
    have hvan := hΔp_prop ⟨(laurentSupport g', laurentSupport h'), hP_mem⟩
      g' h' rfl rfl hg'_0 c hmul'
    apply hc; rw [map_mul, map_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ _) hvan)

end PaperLib.AlgebraicGeometry
