module

public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Basic

import Mathlib.RingTheory.TwoSidedIdeal.BigOperators

/-!
# Reduction Theorem and Hereditary-Saturated Quotients of Leavitt Path Algebras

This module proves the Reduction Theorem for row-finite unweighted Leavitt path algebras over a
field and develops hereditary-saturated closures, complement subquivers, and quotient homomorphisms
modulo vertex-generated ideals:

1. **Reduction Theorem (`namespace Quiver.RowFiniteLeavittPathAlgebra`)**:
   `reduction_theorem` — for any nonzero `x : RowFiniteLeavittPathAlgebra K V` over a field `K`
   and row-finite quiver `V`, there exist `a, b` such that `a * x * b` is either a vertex
   idempotent `vertex v` or a polynomial in a no-exit cycle based at `v` with nonzero constant
   term.
2. **Hereditary-saturated closures and complement subquivers (`namespace Quiver`)**:
   `hereditarySaturatedClosure`, `HereditaryCompl`, `HereditaryCompl.incl`,
   `IsRowFinite.hereditaryCompl`, `isRegularVertex_hereditaryCompl_iff`, and
   `isSink_hereditaryCompl_iff`.
3. **Vertex-generated ideals and quotient homomorphisms**:
   `vertexIdeal`, `vertexIdeal_hereditarySaturatedClosure_eq`, `hereditaryQuotientHom`,
   `hereditaryQuotientHom_surjective`, and `hereditaryQuotientHom_eq_zero_iff`.

## Main declarations

* `Quiver.RowFiniteLeavittPathAlgebra.reduction_theorem`.
* `Quiver.hereditarySaturatedClosure`, `Quiver.HereditaryCompl`, `Quiver.HereditaryCompl.incl`,
  `Quiver.IsRowFinite.hereditaryCompl`, `Quiver.isRegularVertex_hereditaryCompl_iff`,
  `Quiver.isSink_hereditaryCompl_iff`.
* `Quiver.RowFiniteLeavittPathAlgebra.vertexIdeal`,
  `Quiver.RowFiniteLeavittPathAlgebra.vertexIdeal_hereditarySaturatedClosure_eq`,
  `Quiver.RowFiniteLeavittPathAlgebra.hereditaryQuotientHom`,
  `Quiver.RowFiniteLeavittPathAlgebra.hereditaryQuotientHom_surjective`,
  `Quiver.RowFiniteLeavittPathAlgebra.hereditaryQuotientHom_eq_zero_iff`.
-/

@[expose] public section

universe u v w

namespace Quiver

/-! ### 1. Reduction Theorem (Abrams–Ara–Siles Molina, Theorem 2.2.11) -/

namespace RowFiniteLeavittPathAlgebra

section ReductionTheorem

variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]

variable (K V) in
private noncomputable def ghostDegSpan (d : ℕ) :
    Submodule K (RowFiniteLeavittPathAlgebra K V) :=
  Submodule.span K
    {y | ∃ (u v w : V) (p : Path u w) (q : Path v w), q.length ≤ d ∧ y = realPath p * ghostPath q}

private theorem ghostDegSpan_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ghostDegSpan K V d₁ ≤ ghostDegSpan K V d₂ :=
  Submodule.span_mono fun _ ⟨u, v, w, p, q, hlen, hy⟩ ↦ ⟨u, v, w, p, q, hlen.trans h, hy⟩

private theorem exists_mem_ghostDegSpan (x : RowFiniteLeavittPathAlgebra K V) :
    ∃ d : ℕ, x ∈ ghostDegSpan K V d := by
  have hx : x ∈ Submodule.span K (realGhostMonomialSet K V) := by
    rw [span_realGhostMonomialSet_eq_top]; trivial
  refine Submodule.span_induction (p := fun y _ ↦ ∃ d, y ∈ ghostDegSpan K V d)
    (fun y hy ↦ ?_) ⟨0, Submodule.zero_mem _⟩
    (fun _ _ _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ ↦
      ⟨max d₁ d₂, Submodule.add_mem _ (ghostDegSpan_mono (le_max_left _ _) h₁)
        (ghostDegSpan_mono (le_max_right _ _) h₂)⟩)
    (fun c _ _ ⟨d, hd⟩ ↦ ⟨d, Submodule.smul_mem _ c hd⟩) hx
  rcases hy with ⟨u, v, w, p, q, rfl⟩
  exact ⟨q.length, Submodule.subset_span ⟨u, v, w, p, q, le_rfl, rfl⟩⟩

private theorem mul_vertex_mem_ghostDegSpan {d : ℕ} {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ∈ ghostDegSpan K V d) (u : V) : x * vertex u ∈ ghostDegSpan K V d := by
  refine Submodule.span_induction (p := fun y _ ↦ y * vertex u ∈ ghostDegSpan K V d)
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
  rcases hy with ⟨a, b, c, p, q, hlen, rfl⟩
  by_cases hbu : b = u
  · subst hbu
    rw [mul_assoc, ghostPath_mul_vertex]
    exact Submodule.subset_span ⟨a, b, c, p, q, hlen, rfl⟩
  · rw [mul_assoc, ← ghostPath_mul_vertex q, mul_assoc, vertex_mul_vertex_of_ne hbu, mul_zero,
      mul_zero]
    exact Submodule.zero_mem _

private theorem mul_vertex_mem_ghostDegSpan_zero_of_isSink {d : ℕ}
    {x : RowFiniteLeavittPathAlgebra K V} (hx : x ∈ ghostDegSpan K V d)
    {u : V} (hu : TauCeti.Quiver.IsSink u) : x * vertex u ∈ ghostDegSpan K V 0 := by
  refine Submodule.span_induction (p := fun y _ ↦ y * vertex u ∈ ghostDegSpan K V 0)
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
  rcases hy with ⟨a, b, c, p, q, _, rfl⟩
  by_cases hbu : b = u
  · subst hbu
    have hbc : b = c := hu.eq_of_path q
    subst hbc
    obtain rfl := hu.path_self_eq_nil q
    rw [mul_assoc, ghostPath_mul_vertex]
    exact Submodule.subset_span ⟨a, b, b, p, Path.nil, le_rfl, rfl⟩
  · rw [mul_assoc, ← ghostPath_mul_vertex q, mul_assoc, vertex_mul_vertex_of_ne hbu, mul_zero,
      mul_zero]
    exact Submodule.zero_mem _

private theorem mul_arrow_mem_ghostDegSpan {d : ℕ} {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ∈ ghostDegSpan K V (d + 1)) {u z : V} (e : u ⟶ z) :
    x * arrow e ∈ ghostDegSpan K V d := by
  refine Submodule.span_induction (p := fun y _ ↦ y * arrow e ∈ ghostDegSpan K V d)
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
  rcases hy with ⟨a, b, c, p, q, hlen, rfl⟩
  by_cases hbu : b = u
  · subst hbu
    by_cases hq0 : q.length = 0
    · have hbc : b = c := Path.eq_of_length_zero q hq0
      subst hbc
      obtain rfl := Path.eq_nil_of_length_zero q hq0
      rw [ghostPath_nil, realPath_mul_vertex, ← realPath_cons, ← realPath_mul_vertex (p.cons e),
        ← ghostPath_nil z]
      exact Submodule.subset_span ⟨a, z, z, p.cons e, Path.nil, Nat.zero_le d, rfl⟩
    · obtain ⟨w', f, q', rfl⟩ := Path.exists_toPath_comp_of_length_pos (Nat.pos_of_ne_zero hq0)
      rw [Path.length_comp, Path.length_toPath] at hlen
      rw [ghostPath_comp, ghostPath_toPath, mul_assoc, mul_assoc]
      by_cases hstar : (⟨w', f⟩ : Star b) = ⟨z, e⟩
      · obtain ⟨rfl, hf⟩ := Sigma.mk.inj hstar
        obtain rfl := eq_of_heq hf
        rw [ghost_mul_arrow_self, ghostPath_mul_vertex]
        exact Submodule.subset_span ⟨a, w', c, p, q', by omega, rfl⟩
      · rw [ghost_mul_arrow_of_ne (x := ⟨w', f⟩) (y := ⟨z, e⟩) hstar, mul_zero, mul_zero]
        exact Submodule.zero_mem _
  · rw [mul_assoc, ← ghostPath_mul_vertex q, ← vertex_mul_arrow e, mul_assoc,
      ← mul_assoc (vertex b), vertex_mul_vertex_of_ne hbu, zero_mul, mul_zero, mul_zero]
    exact Submodule.zero_mem _

private theorem graded_zero_add_pos_ne_zero {z : V} {c₀ : K} (hc₀ : c₀ ≠ 0)
    {T : Finset (Path z z)} {d : Path z z → K} (hpos : ∀ t ∈ T, 0 < t.length) :
    c₀ • vertex (k := K) z + ∑ t ∈ T, d t • realPath t ≠ 0 := by
  intro h0
  let π₀ : RowFiniteLeavittPathAlgebra K V →+ RowFiniteLeavittPathAlgebra K V :=
    { toFun := fun a ↦ (DirectSum.decompose (unweightedGrading K V) a 0 :
        RowFiniteLeavittPathAlgebra K V)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  have hdec : π₀ (c₀ • vertex z) + ∑ t ∈ T, π₀ (d t • realPath t) = 0 := by
    rw [← map_sum, ← map_add, h0, map_zero]
  have hfirst : π₀ (c₀ • vertex z) = c₀ • vertex z := by
    change (DirectSum.decompose (unweightedGrading K V) (c₀ • vertex z) 0 :
      RowFiniteLeavittPathAlgebra K V) = c₀ • vertex z
    have hmem : c₀ • vertex (k := K) z ∈ unweightedGrading K V 0 :=
      Submodule.smul_mem _ c₀ (vertex_mem_unweightedGrading z)
    rw [DirectSum.decompose_of_mem (unweightedGrading K V) hmem, DirectSum.of_eq_same]
  have hsum : (∑ t ∈ T, π₀ (d t • realPath t)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    change (DirectSum.decompose (unweightedGrading K V) (d t • realPath t) 0 :
      RowFiniteLeavittPathAlgebra K V) = 0
    have hmem : d t • realPath (k := K) t ∈ unweightedGrading K V (t.length : ℤ) :=
      Submodule.smul_mem _ (d t) (realPath_mem_unweightedGrading t)
    have hne : (t.length : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hpos t ht))
    rw [DirectSum.decompose_of_mem (unweightedGrading K V) hmem,
      DirectSum.of_eq_of_ne (t.length : ℤ) 0 _ hne.symm, ZeroMemClass.coe_zero]
  rw [hfirst, hsum, add_zero] at hdec
  have hv : vertex (k := K) z = 0 := by
    rw [← one_smul K (vertex z), ← inv_mul_cancel₀ hc₀, mul_smul, hdec, smul_zero]
  exact vertex_ne_zero z hv

private theorem real_combo_reduction_aux :
    ∀ (n : ℕ) {u v : V} (S : Finset (Path u v)) (c : Path u v → K),
      S.card = n → (∑ p ∈ S, c p • realPath (k := K) p) ≠ 0 →
      ∃ a b : RowFiniteLeavittPathAlgebra K V,
        (∃ w : V, a * (∑ p ∈ S, c p • realPath p) * b = vertex w) ∨
        (∃ (w : V) (cyc : Path w w) (s : Finset ℕ) (coeff : ℕ → K),
          cyc.IsNoExitCycle ∧ 0 ∈ s ∧ coeff 0 ≠ 0 ∧
          a * (∑ p ∈ S, c p • realPath p) * b =
            ∑ m ∈ s, coeff m • realPath (cyc.cyclePowNat m)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v S c hcard hx
    by_cases hS0 : S = ∅
    · subst hS0; simp at hx
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS0
      by_cases hzero : ∃ p ∈ S, c p = 0
      · obtain ⟨p, hpS, hcp⟩ := hzero
        have heq : ∑ q ∈ S, c q • realPath (k := K) q =
            ∑ q ∈ S.erase p, c q • realPath q := by
          rw [← Finset.add_sum_erase S _ hpS, hcp, zero_smul, zero_add]
        rw [heq] at hx ⊢
        exact ih (S.erase p).card (hcard ▸ Finset.card_erase_lt_of_mem hpS) (S.erase p) c rfl hx
      · push Not at hzero
        obtain ⟨p₀, hp₀S, hp₀_min⟩ := Finset.exists_min_image S Path.length hSne
        have hcp₀ : c p₀ ≠ 0 := hzero p₀ hp₀S
        let x : RowFiniteLeavittPathAlgebra K V := ∑ p ∈ S, c p • realPath p
        let y : RowFiniteLeavittPathAlgebra K V := ghostPath p₀ * x
        have hy_expand : y = c p₀ • vertex v +
            ∑ p ∈ S.erase p₀, c p • (ghostPath p₀ * realPath p) := by
          simp only [y, x, ← Finset.add_sum_erase S _ hp₀S, mul_smul_comm,
            ghostPath_mul_realPath_self, Finset.mul_sum]
        let isExt (p : Path u v) : Prop := ∃ r : Path v v, p = p₀.comp r
        let T_src : Finset (Path u v) := (S.erase p₀).filter isExt
        have hy_filt : y = c p₀ • vertex v +
            ∑ p ∈ T_src, c p • (ghostPath p₀ * realPath p) := by
          rw [hy_expand]; congr 1; symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          have hnotExt : ¬ ∃ r : Path v v, p = p₀.comp r := fun h ↦
            hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
          rcases ghostPath_mul_realPath_trichotomy (k := K) p₀ p with ⟨r, hr⟩ | ⟨r, hr⟩ | h0
          · exact False.elim (hnotExt ⟨r, hr⟩)
          · have hle : p₀.length ≤ p.length := hp₀_min p (Finset.mem_of_mem_erase hp)
            have hlen := congrArg Path.length hr
            rw [Path.length_comp] at hlen
            have hr0 : r.length = 0 := by omega
            obtain rfl := Path.eq_nil_of_length_zero r hr0
            rw [Path.comp_nil] at hr
            exact False.elim ((Finset.ne_of_mem_erase hp) hr.symm)
          · rw [h0, smul_zero]
        by_cases hT0 : T_src = ∅
        · rw [hT0, Finset.sum_empty, add_zero] at hy_filt
          refine ⟨(c p₀)⁻¹ • ghostPath p₀, vertex v, Or.inl ⟨v, ?_⟩⟩
          change ((c p₀)⁻¹ • ghostPath p₀) * x * vertex v = vertex v
          rw [smul_mul_assoc, show ghostPath p₀ * x = y from rfl, hy_filt, smul_smul,
            inv_mul_cancel₀ hcp₀, one_smul, vertex_mul_self]
        · have hTne : T_src.Nonempty := Finset.ne_empty_iff_nonempty.mp hT0
          let toTail (p : Path u v) : Path v v :=
            if h : isExt p then h.choose else Path.nil
          have htoTail_eq : ∀ p ∈ T_src, p = p₀.comp (toTail p) := fun p hp ↦ by
            have h : isExt p := (Finset.mem_filter.mp hp).2
            simp only [toTail, dite_eq_left h]; exact h.choose_spec
          have htoTail_pos : ∀ p ∈ T_src, 0 < (toTail p).length := fun p hp ↦ by
            have hpeq := htoTail_eq p hp
            by_contra hle
            have h0 : (toTail p).length = 0 := Nat.eq_zero_of_not_pos hle
            have hnil : toTail p = Path.nil := Path.eq_nil_of_length_zero _ h0
            rw [hnil, Path.comp_nil] at hpeq
            exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_filter _ hp)) hpeq
          have hy_tails : y = c p₀ • vertex v +
              ∑ p ∈ T_src, c p • realPath (toTail p) := by
            rw [hy_filt]; congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            congr 1
            conv_lhs => rw [htoTail_eq p hp]
            rw [ghostPath_mul_realPath_comp]
          by_cases hv : v ∈ noExitCycleVertices V
          · obtain ⟨cyc, hcyc⟩ := mem_noExitCycleVertices_iff_exists_based.mp hv
            have hpow : ∀ p ∈ T_src, ∃ m : ℕ, 0 < m ∧ toTail p = cyc.cyclePowNat m := fun p hp ↦ by
              obtain ⟨m, hm⟩ := hcyc.exists_eq_cyclePowNat (toTail p)
              have hmpos : 0 < m := by
                by_contra h0
                obtain rfl : m = 0 := Nat.eq_zero_of_not_pos h0
                have hlen := htoTail_pos p hp
                rw [hm, Path.cyclePowNat_zero, Path.length_nil] at hlen
                exact Nat.lt_irrefl 0 hlen
              exact ⟨m, hmpos, hm⟩
            let expOf (p : Path u v) : ℕ := if h : p ∈ T_src then (hpow p h).choose else 0
            have hexp_pos : ∀ p ∈ T_src, 0 < expOf p := fun p hp ↦ by
              simp only [expOf, dite_eq_left hp]; exact (hpow p hp).choose_spec.1
            have hexp_eq : ∀ p ∈ T_src, toTail p = cyc.cyclePowNat (expOf p) := fun p hp ↦ by
              simp only [expOf, dite_eq_left hp]; exact (hpow p hp).choose_spec.2
            let s : Finset ℕ := insert 0 (T_src.image expOf)
            let coeff : ℕ → K := fun m ↦
              if m = 0 then c p₀ else ∑ p ∈ T_src.filter (fun p ↦ expOf p = m), c p
            refine ⟨ghostPath p₀, vertex v, Or.inr ⟨v, cyc, s, coeff, hcyc,
              Finset.mem_insert_self 0 _, by simp [coeff, hcp₀], ?_⟩⟩
            change y * vertex v = _
            have hy_v : y * vertex v = y := by
              rw [hy_tails, add_mul, Finset.sum_mul]
              simp only [smul_mul_assoc, vertex_mul_self, realPath_mul_vertex]
            rw [hy_v, hy_tails]
            have h0_notMem : 0 ∉ T_src.image expOf := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro p hp h0; exact Nat.ne_of_gt (hexp_pos p hp) h0
            rw [Finset.sum_insert h0_notMem]
            simp only [coeff, ↓reduceIte, Path.cyclePowNat_zero, realPath_nil]
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (t := T_src.image expOf) (g := expOf)
              (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm0 : m ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hm)
            rw [ite_eq_right hm0, Finset.sum_smul]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [hexp_eq q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2]
          · obtain ⟨p₁, hp₁T⟩ := hTne
            have hr₁_exit : (toTail p₁).HasExit := by
              by_contra hno
              obtain ⟨cyc, hcyc⟩ :=
                Path.exists_isNoExitCycle_of_closed_noExit (htoTail_pos p₁ hp₁T) hno
              exact hv (mem_noExitCycleVertices_iff_exists_based.mpr ⟨cyc, hcyc⟩)
            obtain ⟨a', b', z, r₁, e, r₂, f, hr₁_eq, hfe⟩ := Path.hasExit_iff.mp hr₁_exit
            let β : Path v z := r₁.cons f
            let y' : RowFiniteLeavittPathAlgebra K V := ghostPath β * y * realPath β
            have hkill : ghostPath (k := K) β * realPath (toTail p₁) * realPath β = 0 := by
              rw [hr₁_eq, realPath_comp, realPath_cons, ghostPath_cons]
              simp only [mul_assoc]
              rw [← mul_assoc (ghostPath r₁), ghostPath_mul_realPath_self,
                ← mul_assoc (vertex a'), vertex_mul_arrow, ← mul_assoc (ghost f),
                ghost_mul_arrow_of_ne (x := ⟨z, f⟩) (y := ⟨b', e⟩) hfe, zero_mul]
            have hconj : ∀ p ∈ T_src.erase p₁,
                ghostPath (k := K) β * realPath (toTail p) * realPath β = 0 ∨
                ∃ t : Path z z, 0 < t.length ∧
                  ghostPath (k := K) β * realPath (toTail p) * realPath β = realPath t := by
              intro p hp
              have hpT := Finset.mem_of_mem_erase hp
              have hpos := htoTail_pos p hpT
              rcases ghostPath_mul_realPath_trichotomy (k := K) β (toTail p) with
                  ⟨s', hs'⟩ | ⟨s', hs'⟩ | h0
              · right; refine ⟨s'.comp β, ?_, ?_⟩
                · rw [Path.length_comp]
                  have hβ : 0 < β.length := by simp [β]
                  omega
                · rw [hs', ghostPath_mul_realPath_comp, realPath_comp]
              · have hs'lt : s'.length < ((toTail p).comp s').length := by
                  rw [Path.length_comp]; omega
                rw [hs', ghostPath_comp_mul_realPath]
                rcases ghostPath_mul_realPath_trichotomy (k := K) s' ((toTail p).comp s') with
                    ⟨t, ht⟩ | ⟨t, ht⟩ | h0
                · right; refine ⟨t, ?_, ?_⟩
                  · have hlen := congrArg Path.length ht
                    rw [Path.length_comp, Path.length_comp] at hlen; omega
                  · rw [ht, ghostPath_mul_realPath_comp]
                · exfalso
                  have hlen := congrArg Path.length ht
                  rw [Path.length_comp] at hlen; omega
                · exact Or.inl h0
              · exact Or.inl (by rw [h0, zero_mul])
            let surviving := (T_src.erase p₁).filter
              (fun p ↦ ∃ t : Path z z, 0 < t.length ∧
                ghostPath (k := K) β * realPath (toTail p) * realPath β = realPath t)
            let mapPath (p : Path u v) : Path z z :=
              if h : ∃ t : Path z z, 0 < t.length ∧
                ghostPath (k := K) β * realPath (toTail p) * realPath β = realPath t then
                h.choose else Path.nil
            let T_pos : Finset (Path z z) := surviving.image mapPath
            let d_pos : Path z z → K := fun t ↦
              ∑ p ∈ surviving.filter (fun p ↦ mapPath p = t), c p
            have hT_pos_len : ∀ t ∈ T_pos, 0 < t.length := by
              intro t ht
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
              have hex := (Finset.mem_filter.mp hp).2
              simp only [mapPath, dite_eq_left hex]; exact hex.choose_spec.1
            have hy'_eq : y' = c p₀ • vertex z + ∑ t ∈ T_pos, d_pos t • realPath t := by
              simp only [y', hy_tails, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
                ghostPath_mul_vertex, ghostPath_mul_realPath_self, Finset.mul_sum, Finset.sum_mul]
              congr 1
              rw [← Finset.add_sum_erase T_src _ hp₁T, hkill, smul_zero, zero_add]
              have hfilt : ∑ p ∈ T_src.erase p₁,
                    c p • (ghostPath (k := K) β * realPath (toTail p) * realPath β) =
                  ∑ p ∈ surviving,
                    c p • (ghostPath (k := K) β * realPath (toTail p) * realPath β) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
                rcases hconj p hp with h0 | hex
                · rw [h0, smul_zero]
                · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hp, hex⟩))
              rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := T_pos) (g := mapPath)
                (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hqS := (Finset.mem_filter.mp hq).1
              have hqeq := (Finset.mem_filter.mp hq).2
              have hex := (Finset.mem_filter.mp hqS).2
              rw [← hqeq]; simp only [mapPath, dite_eq_left hex]
              congr 1; exact hex.choose_spec.2
            have hnil_notMem : (Path.nil : Path z z) ∉ T_pos := fun h ↦
              Nat.lt_irrefl 0 (hT_pos_len Path.nil h)
            let T_all : Finset (Path z z) := insert Path.nil T_pos
            let d_all : Path z z → K := fun t ↦ if t = Path.nil then c p₀ else d_pos t
            have hy'_sum : y' = ∑ t ∈ T_all, d_all t • realPath t := by
              rw [hy'_eq, Finset.sum_insert hnil_notMem]
              simp only [d_all, ↓reduceIte, realPath_nil]
              congr 1
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have hne : t ≠ Path.nil := fun h ↦ hnil_notMem (h ▸ ht)
              simp only [hne, ↓reduceIte]
            have hy'_ne : y' ≠ 0 := hy'_eq ▸ graded_zero_add_pos_ne_zero hcp₀ hT_pos_len
            have hT_all_card : T_all.card < n := by
              have h1 : T_all.card = T_pos.card + 1 := Finset.card_insert_of_notMem hnil_notMem
              have h2 : T_pos.card ≤ surviving.card := Finset.card_image_le
              have h3 : surviving.card ≤ (T_src.erase p₁).card := Finset.card_filter_le _ _
              have h4 : (T_src.erase p₁).card < T_src.card := Finset.card_erase_lt_of_mem hp₁T
              have h5 : T_src.card ≤ (S.erase p₀).card := Finset.card_filter_le _ _
              have h6 : (S.erase p₀).card < S.card := Finset.card_erase_lt_of_mem hp₀S
              omega
            obtain ⟨a₁, b₁, hres⟩ :=
              ih T_all.card hT_all_card T_all d_all rfl (hy'_sum ▸ hy'_ne)
            rw [← hy'_sum] at hres
            refine ⟨a₁ * ghostPath β * ghostPath p₀, realPath β * b₁, ?_⟩
            have hassoc : (a₁ * ghostPath β * ghostPath p₀) * x * (realPath β * b₁) =
                a₁ * y' * b₁ := by
              simp only [y', y, mul_assoc]
            rw [hassoc]
            exact hres

/-- Reduction theorem for Leavitt path algebras: for any nonzero element `x` of
`RowFiniteLeavittPathAlgebra K V` over a field `K` and row-finite quiver `V`, there exist `a, b`
such that either `a * x * b = vertex v` for some `v : V`, or `a * x * b` is a polynomial in a
no-exit cycle `c : Path v v` with nonzero constant term. -/
theorem reduction_theorem (hrow : IsRowFinite V) {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ≠ 0) :
    ∃ a b : RowFiniteLeavittPathAlgebra K V,
      (∃ v : V, a * x * b = vertex v) ∨
      (∃ (v : V) (c : Path v v) (s : Finset ℕ) (coeff : ℕ → K),
        c.IsNoExitCycle ∧ 0 ∈ s ∧ coeff 0 ≠ 0 ∧
        a * x * b = ∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)) := by
  classical
  obtain ⟨d, hd⟩ := exists_mem_ghostDegSpan x
  suffices ∀ d : ℕ, ∀ x : RowFiniteLeavittPathAlgebra K V, x ≠ 0 → x ∈ ghostDegSpan K V d →
      ∃ a b : RowFiniteLeavittPathAlgebra K V,
        (∃ v : V, a * x * b = vertex v) ∨
        (∃ (v : V) (c : Path v v) (s : Finset ℕ) (coeff : ℕ → K),
          c.IsNoExitCycle ∧ 0 ∈ s ∧ coeff 0 ≠ 0 ∧
          a * x * b = ∑ m ∈ s, coeff m • realPath (c.cyclePowNat m)) from this d x hx hd
  intro d
  induction d with
  | zero =>
    intro x hx hmem
    obtain ⟨F, hL, hR⟩ := exists_finsetVertexSum_mul_eq K V x
    have huv : ∃ u ∈ F, ∃ v ∈ F, vertex (k := K) u * x * vertex v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      have hLR : (finsetVertexSum F * x) * finsetVertexSum F = x := by rw [hL, hR]
      rw [← hLR, finsetVertexSum_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun v hv ↦ hall u hu v hv
    obtain ⟨u, _, v, _, huv_ne⟩ := huv
    have hspan_uv : vertex (k := K) u * x * vertex v ∈
        Submodule.span K (Set.range (realPath (k := K) (u := u) (v := v))) := by
      refine Submodule.span_induction
        (p := fun y _ ↦ vertex u * y * vertex v ∈ Submodule.span K (Set.range _))
        (fun y hy ↦ ?_) (by simp)
        (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add, add_mul]; exact Submodule.add_mem _ ih₁ ih₂)
        (fun c _ _ ih ↦ by rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hmem
      rcases hy with ⟨a, b, w, p, q, hlen, rfl⟩
      have hbw : b = w := Path.eq_of_length_zero q (Nat.eq_zero_of_le_zero hlen)
      subst hbw
      obtain rfl := Path.eq_nil_of_length_zero q (Nat.eq_zero_of_le_zero hlen)
      rw [ghostPath_nil, realPath_mul_vertex]
      by_cases hau : u = a
      · subst hau
        by_cases hbv : b = v
        · subst hbv
          rw [vertex_mul_realPath, realPath_mul_vertex]
          exact Submodule.subset_span ⟨p, rfl⟩
        · rw [vertex_mul_realPath, ← realPath_mul_vertex p, mul_assoc,
            vertex_mul_vertex_of_ne hbv, mul_zero]
          exact Submodule.zero_mem _
      · rw [← vertex_mul_realPath p, ← mul_assoc, vertex_mul_vertex_of_ne hau, zero_mul, zero_mul]
        exact Submodule.zero_mem _
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan_uv
    rw [Finsupp.sum] at hf
    obtain ⟨a, b, hres⟩ :=
      real_combo_reduction_aux f.support.card f.support f rfl (hf.symm ▸ huv_ne)
    rw [hf] at hres
    refine ⟨a * vertex u, vertex v * b, ?_⟩
    have hassoc : (a * vertex u) * x * (vertex v * b) = a * (vertex u * x * vertex v) * b := by
      simp only [mul_assoc]
    rw [hassoc]; exact hres
  | succ d ih =>
    intro x hx hmem
    obtain ⟨F, -, hR⟩ := exists_finsetVertexSum_mul_eq K V x
    have hu_ex : ∃ u ∈ F, x * vertex (k := K) u ≠ 0 := by
      by_contra hall; push Not at hall
      apply hx; rw [← hR, finsetVertexSum_def, Finset.mul_sum]
      exact Finset.sum_eq_zero fun u hu ↦ hall u hu
    obtain ⟨u, _, hu_ne⟩ := hu_ex
    by_cases hdrop : x * vertex u ∈ ghostDegSpan K V d
    · obtain ⟨a, b, hres⟩ := ih (x * vertex u) hu_ne hdrop
      refine ⟨a, vertex u * b, ?_⟩
      have hassoc : a * x * (vertex u * b) = a * (x * vertex u) * b := by simp only [mul_assoc]
      rw [hassoc]; exact hres
    · have hnotSink : ¬ TauCeti.Quiver.IsSink u := fun hsink ↦
        hdrop (ghostDegSpan_mono (Nat.zero_le d)
          (mul_vertex_mem_ghostDegSpan_zero_of_isSink hmem hsink))
      have hreg : IsRegularVertex u := (hrow.isRegularVertex_iff_not_isSink).mpr hnotSink
      have he_ex : ∃ s : Star u, (x * vertex u) * arrow s.2 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hu_ne
        have hxu : x * vertex (k := K) u = (x * vertex u) * vertex u := by
          rw [mul_assoc, vertex_mul_self]
        rw [hxu]
        nth_rw 2 [← sum_arrow_mul_ghost hreg]
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [← mul_assoc, hall s, zero_mul]
      obtain ⟨s, hs_ne⟩ := he_ex
      have hs_mem : (x * vertex u) * arrow s.2 ∈ ghostDegSpan K V d :=
        mul_arrow_mem_ghostDegSpan (mul_vertex_mem_ghostDegSpan hmem u) s.2
      obtain ⟨a, b, hres⟩ := ih ((x * vertex u) * arrow s.2) hs_ne hs_mem
      refine ⟨a, vertex u * arrow s.2 * b, ?_⟩
      have hassoc : a * x * (vertex u * arrow s.2 * b) =
          a * (x * vertex u * arrow s.2) * b := by simp only [mul_assoc]
      rw [hassoc]; exact hres

end ReductionTheorem

end RowFiniteLeavittPathAlgebra

/-! ### 2. Hereditary-saturated closure, complement subquivers, and quotient homomorphisms -/

section HereditaryClosureAndCompl

variable {V : Type u} [Quiver.{v} V]

/-- The least hereditary saturated vertex subset containing `X : Set V`. -/
def hereditarySaturatedClosure (X : Set V) : HereditarySaturatedSet V :=
  sInf {H : HereditarySaturatedSet V | X ⊆ H}

/-- Definitional unfolding of `Quiver.hereditarySaturatedClosure`. -/
theorem hereditarySaturatedClosure_def (X : Set V) :
    hereditarySaturatedClosure X = sInf {H : HereditarySaturatedSet V | X ⊆ H} := rfl

/-- `X` is contained in its hereditary saturated closure. -/
theorem subset_hereditarySaturatedClosure (X : Set V) :
    X ⊆ (hereditarySaturatedClosure X : Set V) := fun _ hx ↦
  HereditarySaturatedSet.mem_sInf.mpr fun _ hH ↦ hH hx

/-- Universal property of `hereditarySaturatedClosure`. -/
theorem hereditarySaturatedClosure_le_iff {X : Set V} {H : HereditarySaturatedSet V} :
    hereditarySaturatedClosure X ≤ H ↔ X ⊆ H :=
  ⟨fun hle ↦ (subset_hereditarySaturatedClosure X).trans hle, fun hsub ↦ sInf_le hsub⟩

private def satStep (X : Set V) : ℕ → Set V
  | 0 => X
  | n + 1 => satStep X n ∪ {u : V | IsRegularVertex u ∧ ∀ s : Star u, s.1 ∈ satStep X n}

private theorem satStep_mono (X : Set V) {m n : ℕ} (h : m ≤ n) : satStep X m ⊆ satStep X n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem isHereditarySet_satStep {X : Set V} (hX : IsHereditarySet X) (n : ℕ) :
    IsHereditarySet (satStep X n) := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    rintro u w (hu | ⟨_, hall⟩) ⟨e⟩
    · exact Or.inl (ih.mem_of_hom hu e)
    · exact Or.inl (hall ⟨w, e⟩)

/-- For a hereditary vertex set `X`, its hereditary saturated closure coincides with the
countable union of iterative saturation steps. -/
private theorem hereditarySaturatedClosure_eq_iUnion_satStep {X : Set V} (hX : IsHereditarySet X) :
    (hereditarySaturatedClosure X : Set V) = ⋃ n : ℕ, satStep X n := by
  have hher : IsHereditarySet (⋃ n : ℕ, satStep X n) := by
    rintro u w hu ⟨e⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨n, (isHereditarySet_satStep hX n).mem_of_hom hn e⟩
  have hsat : IsSaturatedSet (⋃ n : ℕ, satStep X n) := by
    classical
    intro u hu hall
    have hex : ∀ s : Star u, ∃ n : ℕ, s.1 ∈ satStep X n := fun s ↦ Set.mem_iUnion.mp (hall s)
    let S : Finset (Star u) :=
      (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset
    let N : ℕ := S.sup fun s ↦ (hex s).choose
    refine Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨hu, fun s ↦ ?_⟩⟩
    have hsS : s ∈ S := by simp [S]
    exact satStep_mono X (Finset.le_sup (f := fun s ↦ (hex s).choose) hsS) (hex s).choose_spec
  let U : HereditarySaturatedSet V := HereditarySaturatedSet.ofSet (⋃ n, satStep X n) ⟨hher, hsat⟩
  apply Set.Subset.antisymm
  · exact hereditarySaturatedClosure_le_iff (H := U).mpr fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩
  · intro u hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    clear hu
    induction n generalizing u with
    | zero => exact subset_hereditarySaturatedClosure X hn
    | succ n ih =>
      rcases hn with hprev | ⟨hreg, hall⟩
      · exact ih hprev
      · exact (hereditarySaturatedClosure X).mem_of_star hreg fun s ↦ ih (hall s)

/-- The complement vertex type `{u : V // u ∉ H}` bundled as a structure carrying the induced full
subquiver structure. -/
@[ext]
structure HereditaryCompl (H : Set V) : Type u where
  /-- Underlying vertex in `V`. -/
  val : V
  /-- Proof that `val` lies outside `H`. -/
  notMem : val ∉ H

namespace HereditaryCompl

/-- Full induced quiver structure on `HereditaryCompl H`. -/
instance instQuiver (H : Set V) : Quiver.{v} (HereditaryCompl H) where
  Hom u v := u.val ⟶ v.val

/-- Canonical inclusion prefunctor `HereditaryCompl H ⥤q V`. -/
def incl (H : Set V) : HereditaryCompl H ⥤q V where
  obj u := u.val
  map e := e

@[simp, grind =] theorem incl_obj (H : Set V) (u : HereditaryCompl H) :
    (incl H).obj u = u.val := rfl

@[simp, grind =] theorem incl_map (H : Set V) {u v : HereditaryCompl H} (e : u ⟶ v) :
    (incl H).map e = e := rfl

omit [Quiver V] in
/-- `HereditaryCompl.val` is injective. -/
theorem val_injective (H : Set V) : Function.Injective (val (H := H)) :=
  fun _ _ h ↦ HereditaryCompl.ext h

/-- Canonical embedding `Star u ↪ Star u.val` for `u : HereditaryCompl H`. -/
def starEmbedding {H : Set V} (u : HereditaryCompl H) : Star u ↪ Star u.val where
  toFun x := ⟨x.1.val, x.2⟩
  inj' := by
    rintro ⟨⟨x₁, _⟩, e₁⟩ ⟨⟨x₂, _⟩, e₂⟩ h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq he; rfl

/-- Mapping a path along `HereditaryCompl.incl H` preserves path length. -/
@[simp, grind =] theorem length_mapPath {H : Set V} {u w : HereditaryCompl H} (p : Path u w) :
    ((incl H).mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => rw [Prefunctor.mapPath_cons, Path.length_cons, Path.length_cons, ih]

/-- Vertices of `(incl H).mapPath p` are the images of `p.vertices`. -/
theorem vertices_mapPath {H : Set V} {u w : HereditaryCompl H} (p : Path u w) :
    ((incl H).mapPath p).vertices = p.vertices.map (incl H).obj := by
  induction p with
  | nil => simp [Prefunctor.mapPath_nil, Path.vertices_nil]
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, Path.vertices_cons, Path.vertices_cons, List.map_concat, ih]

/-- Every vertex of `(incl H).mapPath p` lies outside `H`. -/
theorem mapPath_vertex_notMem {H : Set V} {u w : HereditaryCompl H}
    (p : Path u w) {x : V} (hx : x ∈ ((incl H).mapPath p).vertices) : x ∉ H := by
  induction p with
  | nil =>
    simp only [Prefunctor.mapPath_nil, Path.vertices_nil, List.mem_singleton] at hx
    exact hx ▸ u.notMem
  | @cons a b p' e ih =>
    rw [Prefunctor.mapPath_cons, Path.mem_vertices_cons] at hx
    rcases hx with hmem | rfl
    · exact ih hmem
    · exact b.notMem

/-- Mapping a cycle along `HereditaryCompl.incl H` produces a cycle in `V`. -/
theorem isCycle_mapPath {H : Set V} {v : HereditaryCompl H} {c : Path v v} (hc : c.IsCycle) :
    ((incl H).mapPath c).IsCycle := by
  refine ⟨by rw [length_mapPath]; exact hc.1, ?_⟩
  rw [vertices_mapPath, ← List.map_dropLast]
  exact hc.2.map (val_injective H)

end HereditaryCompl

/-- The complement subquiver `HereditaryCompl H` of a row-finite quiver is row-finite. -/
theorem IsRowFinite.hereditaryCompl (hrow : IsRowFinite V) (H : Set V) :
    IsRowFinite (HereditaryCompl H) := fun u ↦
  have _ : Finite (Star u.val) := hrow u.val
  Finite.of_injective (HereditaryCompl.starEmbedding u) (HereditaryCompl.starEmbedding u).injective

/-- For a saturated set `H` in a row-finite quiver `V`, a vertex `u : HereditaryCompl H` is regular
in `HereditaryCompl H` iff `u.val` is regular in `V`. -/
theorem isRegularVertex_hereditaryCompl_iff (hrow : IsRowFinite V) {H : Set V}
    (hH : IsSaturatedSet H) (u : HereditaryCompl H) :
    IsRegularVertex u ↔ IsRegularVertex u.val := by
  have hfin_u : Finite (Star u) := (hrow.hereditaryCompl H) u
  rw [isRegularVertex_iff_nonempty_star, isRegularVertex_iff_nonempty_star]
  refine ⟨fun ⟨⟨x⟩, _⟩ ↦ ⟨⟨HereditaryCompl.starEmbedding u x⟩, hrow u.val⟩,
    fun ⟨⟨s₀⟩, _⟩ ↦ ⟨?_, hfin_u⟩⟩
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact u.notMem (hH ⟨⟨s₀⟩, hrow u.val⟩ fun s ↦ by
    by_contra hs; exact isEmptyElim (⟨⟨s.1, hs⟩, s.2⟩ : Star u))

/-- For a saturated set `H` in a row-finite quiver `V`, a vertex `u : HereditaryCompl H` is a sink
in `HereditaryCompl H` iff `u.val` is a sink in `V`. -/
theorem isSink_hereditaryCompl_iff (hrow : IsRowFinite V) {H : Set V}
    (hH : IsSaturatedSet H) (u : HereditaryCompl H) :
    TauCeti.Quiver.IsSink u ↔ TauCeti.Quiver.IsSink u.val := by
  rw [← not_iff_not, ← (hrow.hereditaryCompl H).isRegularVertex_iff_not_isSink,
    ← hrow.isRegularVertex_iff_not_isSink]
  exact isRegularVertex_hereditaryCompl_iff hrow hH u

end HereditaryClosureAndCompl

/-! ### 3. Vertex-generated ideals and quotient homomorphisms -/

namespace RowFiniteLeavittPathAlgebra

section QuotientHom

variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V]

/-- The two-sided ideal `I(X)` of `RowFiniteLeavittPathAlgebra k V` generated by `vertex '' X`. -/
noncomputable def vertexIdeal (X : Set V) : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V) :=
  TwoSidedIdeal.span (vertex '' X)

/-- Definitional unfolding of `RowFiniteLeavittPathAlgebra.vertexIdeal`. -/
theorem vertexIdeal_def (X : Set V) :
    vertexIdeal k X = TwoSidedIdeal.span (vertex '' X) := rfl

/-- `noExitCycleIdeal k V` coincides definitionally with `vertexIdeal k (noExitCycleVertices V)`. -/
theorem noExitCycleIdeal_eq_vertexIdeal :
    noExitCycleIdeal k V = vertexIdeal k (noExitCycleVertices V) := rfl

/-- For any hereditary vertex subset `X`, its hereditary saturated closure generates the same
two-sided ideal as `X`. -/
theorem vertexIdeal_hereditarySaturatedClosure_eq {X : Set V} (hX : IsHereditarySet X) :
    vertexIdeal k (hereditarySaturatedClosure X : Set V) = vertexIdeal k X := by
  apply le_antisymm
  · rw [vertexIdeal_def, TwoSidedIdeal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [hereditarySaturatedClosure_eq_iUnion_satStep hX, Set.mem_iUnion] at hu
    obtain ⟨n, hn⟩ := hu
    induction n generalizing u with
    | zero => exact TwoSidedIdeal.subset_span ⟨u, hn, rfl⟩
    | succ n ih =>
      rcases hn with hprev | ⟨hreg, hall⟩
      · exact ih u hprev
      · rw [← sum_arrow_mul_ghost hreg]
        refine TwoSidedIdeal.finsetSum_mem _ _ _ fun s _ ↦ ?_
        rw [← arrow_mul_vertex s.2, mul_assoc]
        exact TwoSidedIdeal.mul_mem_left _ _ _
          (TwoSidedIdeal.mul_mem_right _ _ _ (ih s.1 (hall s)))
  · exact TwoSidedIdeal.span_mono (Set.image_mono (subset_hereditarySaturatedClosure X))

/-- Canonical quotient homomorphism
`RowFiniteLeavittPathAlgebra k V →ₙₐ[k] RowFiniteLeavittPathAlgebra k (HereditaryCompl H)`
killing `vertex u` for `u ∈ H`. -/
noncomputable def hereditaryQuotientHom (H : HereditarySaturatedSet V) :
    RowFiniteLeavittPathAlgebra k V →ₙₐ[k]
      RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V)) := by
  classical
  let vp : V → RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V)) := fun u ↦
    if hu : u ∈ H then 0 else vertex ⟨u, hu⟩
  let ep : ∀ ⦃a b : V⦄, (a ⟶ b) → RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V)) :=
    fun a b e ↦ if ha : a ∈ H then 0 else if hb : b ∈ H then 0
      else arrow (a := (⟨a, ha⟩ : HereditaryCompl (H : Set V)))
        (b := (⟨b, hb⟩ : HereditaryCompl (H : Set V))) e
  let gp : ∀ ⦃a b : V⦄, (a ⟶ b) → RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V)) :=
    fun a b e ↦ if ha : a ∈ H then 0 else if hb : b ∈ H then 0
      else ghost (a := (⟨a, ha⟩ : HereditaryCompl (H : Set V)))
        (b := (⟨b, hb⟩ : HereditaryCompl (H : Set V))) e
  refine lift (vp := vp) (ep := ep) (gp := gp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u; simp only [vp]; split_ifs <;> simp
  · intro u v hne; simp only [vp]; split_ifs with hu hv
    · exact zero_mul 0
    · exact zero_mul _
    · exact mul_zero _
    · exact vertex_mul_vertex_of_ne (fun h ↦ hne (congrArg HereditaryCompl.val h))
  · intro a b e; simp only [vp, ep]; split_ifs <;> simp
  · intro a b e; simp only [vp, ep]; split_ifs <;> simp
  · intro a b e; simp only [vp, gp]; split_ifs <;> simp
  · intro a b e; simp only [vp, gp]; split_ifs <;> simp
  · intro a b e; simp only [vp, ep, gp]; split_ifs with ha hb
    · exact zero_mul 0
    · exact False.elim (hb (H.mem_of_hom ha e))
    · exact zero_mul 0
    · exact ghost_mul_arrow_self _
  · intro u x y hxy; simp only [ep, gp]
    by_cases hu : u ∈ H
    · simp only [dite_eq_left hu, zero_mul]
    · by_cases hx : x.1 ∈ H
      · simp only [dite_eq_right hu, dite_eq_left hx, zero_mul]
      · by_cases hy : y.1 ∈ H
        · simp only [dite_eq_right hu, dite_eq_right hx, dite_eq_left hy, mul_zero]
        · simp only [dite_eq_right hu, dite_eq_right hx, dite_eq_right hy]
          exact ghost_mul_arrow_of_ne
            (x := (⟨⟨x.1, hx⟩, x.2⟩ : Star (⟨u, hu⟩ : HereditaryCompl (H : Set V))))
            (y := (⟨⟨y.1, hy⟩, y.2⟩ : Star (⟨u, hu⟩ : HereditaryCompl (H : Set V))))
            (fun h ↦ hxy (by
              have h1 : x.1 = y.1 := congrArg (fun s : Star _ ↦ s.1.val) h
              have h2 : x.2 ≍ y.2 := (Sigma.mk.inj h).2
              exact Sigma.ext h1 h2))
  · intro u hu
    simp only [vp, ep, gp]
    split_ifs with huH
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp
    · let u' : HereditaryCompl (H : Set V) := ⟨u, huH⟩
      have hfin_sub : Finite (Star u') :=
        have _ : Finite (Star u) := hu.2
        Finite.of_injective (HereditaryCompl.starEmbedding u')
          (HereditaryCompl.starEmbedding u').injective
      have hne_sub : Nonempty (Star u') := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        exact huH (H.mem_of_star hu fun s ↦ by
          by_contra hs; exact isEmptyElim (⟨⟨s.1, hs⟩, s.2⟩ : Star u'))
      have hreg_sub : IsRegularVertex u' := ⟨hne_sub, hfin_sub⟩
      rw [← sum_arrow_mul_ghost (k := k) hreg_sub]
      let S_amb := (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset
      let S_sub := (@Set.finite_univ (Star u') hfin_sub).toFinset
      have hsimp : (∑ x ∈ S_amb,
            (if hb : x.1 ∈ H then 0 else
              arrow (k := k) (a := u') (b := (⟨x.1, hb⟩ : HereditaryCompl (H : Set V))) x.2) *
            (if hb : x.1 ∈ H then 0 else
              ghost (k := k) (a := u') (b := (⟨x.1, hb⟩ : HereditaryCompl (H : Set V))) x.2)) =
          ∑ x ∈ S_amb.filter (fun x ↦ x.1 ∉ H),
            (if hb : x.1 ∈ H then 0 else
              arrow (k := k) (a := u') (b := (⟨x.1, hb⟩ : HereditaryCompl (H : Set V))) x.2) *
            (if hb : x.1 ∈ H then 0 else
              ghost (k := k) (a := u') (b := (⟨x.1, hb⟩ : HereditaryCompl (H : Set V))) x.2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnot ↦ ?_
        have hxH : x.1 ∈ H := by
          by_contra hx; exact hnot (Finset.mem_filter.mpr ⟨by simp [S_amb], hx⟩)
        simp [hxH]
      rw [hsimp]
      refine Finset.sum_nbij'
        (fun x ↦ if hx : x.1 ∈ H then Classical.choice hne_sub else ⟨⟨x.1, hx⟩, x.2⟩)
        (fun y ↦ ⟨y.1.val, y.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro y _; exact Finset.mem_filter.mpr ⟨by simp [S_amb], y.1.notMem⟩
      · intro x hx
        have hxnot : x.1 ∉ H := (Finset.mem_filter.mp hx).2
        rw [dite_eq_right hxnot]
      · intro y _; exact dite_eq_right (show y.1.val ∉ H from y.1.notMem)
      · intro x hx
        have hxnot : x.1 ∉ H := (Finset.mem_filter.mp hx).2
        simp only [dite_eq_right hxnot]
        set s : Star u' := if hx : x.1 ∈ H then Classical.choice hne_sub else ⟨⟨x.1, hx⟩, x.2⟩
        have hs : s = ⟨⟨x.1, hxnot⟩, x.2⟩ := dite_eq_right hxnot
        rw [hs]

@[simp, grind =] theorem hereditaryQuotientHom_vertex_of_mem (H : HereditarySaturatedSet V)
    {u : V} (hu : u ∈ H) : hereditaryQuotientHom k H (vertex u) = 0 := by
  classical
  rw [hereditaryQuotientHom, lift_vertex]
  exact dite_eq_left hu

@[simp, grind =] theorem hereditaryQuotientHom_vertex_of_notMem (H : HereditarySaturatedSet V)
    {u : V} (hu : u ∉ H) :
    hereditaryQuotientHom k H (vertex u) = vertex (⟨u, hu⟩ : HereditaryCompl (H : Set V)) := by
  classical
  rw [hereditaryQuotientHom, lift_vertex]
  exact dite_eq_right hu

@[simp, grind =] theorem hereditaryQuotientHom_arrow_of_notMem (H : HereditarySaturatedSet V)
    {a b : HereditaryCompl (H : Set V)} (e : a ⟶ b) :
    hereditaryQuotientHom k H (arrow (a := a.val) (b := b.val) e) = arrow e := by
  classical
  rw [hereditaryQuotientHom, lift_arrow,
    dite_eq_right (show a.val ∉ H from a.notMem),
    dite_eq_right (show b.val ∉ H from b.notMem)]

@[simp, grind =] theorem hereditaryQuotientHom_ghost_of_notMem (H : HereditarySaturatedSet V)
    {a b : HereditaryCompl (H : Set V)} (e : a ⟶ b) :
    hereditaryQuotientHom k H (ghost (a := a.val) (b := b.val) e) = ghost e := by
  classical
  rw [hereditaryQuotientHom, lift_ghost,
    dite_eq_right (show a.val ∉ H from a.notMem),
    dite_eq_right (show b.val ∉ H from b.notMem)]

/-- `hereditaryQuotientHom k H` maps `realPath ((HereditaryCompl.incl H).mapPath p)` to
`realPath p`. -/
@[simp, grind =] theorem hereditaryQuotientHom_realPath_mapPath (H : HereditarySaturatedSet V)
    {u w : HereditaryCompl (H : Set V)} (p : Path u w) :
    hereditaryQuotientHom k H (realPath ((HereditaryCompl.incl (H : Set V)).mapPath p)) =
      realPath p := by
  induction p with
  | nil => exact hereditaryQuotientHom_vertex_of_notMem k H u.notMem
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, realPath_cons, map_mul, ih, realPath_cons]
    congr 1
    exact hereditaryQuotientHom_arrow_of_notMem k H e

/-- `hereditaryQuotientHom k H` is surjective. -/
theorem hereditaryQuotientHom_surjective (H : HereditarySaturatedSet V) :
    Function.Surjective (hereditaryQuotientHom k H) := by
  let R : NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V))) :=
    { carrier := Set.range (hereditaryQuotientHom k H)
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
      smul_mem' := by rintro r _ ⟨a, rfl⟩; exact ⟨r • a, map_smul _ r a⟩ }
  let incl : R →ₙₐ[k] RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V)) :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sec : RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V)) →ₙₐ[k] R :=
    lift (vp := fun u ↦ (⟨vertex u, ⟨vertex u.val,
        hereditaryQuotientHom_vertex_of_notMem k H u.notMem⟩⟩ : R))
      (ep := fun a b e ↦ ⟨arrow e, ⟨arrow (a := a.val) (b := b.val) e,
        hereditaryQuotientHom_arrow_of_notMem k H e⟩⟩)
      (gp := fun a b e ↦ ⟨ghost e, ⟨ghost (a := a.val) (b := b.val) e,
        hereditaryQuotientHom_ghost_of_notMem k H e⟩⟩)
      (h_idem := fun u ↦ Subtype.ext (vertex_mul_self u))
      (h_orth := fun _ _ h ↦ Subtype.ext (vertex_mul_vertex_of_ne h))
      (h_ve := fun _ _ e ↦ Subtype.ext (vertex_mul_arrow e))
      (h_ev := fun _ _ e ↦ Subtype.ext (arrow_mul_vertex e))
      (h_vg := fun _ _ e ↦ Subtype.ext (vertex_mul_ghost e))
      (h_gv := fun _ _ e ↦ Subtype.ext (ghost_mul_vertex e))
      (h_ck1_diag := fun _ _ e ↦ Subtype.ext (ghost_mul_arrow_self e))
      (h_ck1_off := fun _ _ _ h ↦ Subtype.ext (ghost_mul_arrow_of_ne h))
      (h_ck2 := fun u hu ↦ Subtype.ext (by
        change incl (∑ x ∈ _, _) = vertex u
        rw [map_sum]; exact sum_arrow_mul_ghost hu))
  have hcomp : incl.comp sec = NonUnitalAlgHom.id k _ := by
    apply hom_ext
    · intro u; simp [incl, sec]
    · intro _ _ e; simp [incl, sec]
    · intro _ _ e; simp [incl, sec]
  intro y
  have hy := DFunLike.congr_fun hcomp y
  change (sec y).val = y at hy
  rw [← hy]
  exact (sec y).property

/-- For a row-finite quiver `V` and hereditary saturated subset `H`, the kernel of
`hereditaryQuotientHom k H` is precisely `vertexIdeal k (H : Set V)`. -/
theorem hereditaryQuotientHom_eq_zero_iff (hrow : IsRowFinite V) (H : HereditarySaturatedSet V)
    {x : RowFiniteLeavittPathAlgebra k V} :
    hereditaryQuotientHom k H x = 0 ↔ x ∈ vertexIdeal k (H : Set V) := by
  let I := vertexIdeal k (H : Set V)
  constructor
  · intro hx0
    let _mod : Module k (RowFiniteLeavittPathAlgebra k V ⧸ I) :=
      { smul := fun c ↦ Quotient.map' (c • ·) fun _ _ hab ↦ TwoSidedIdeal.quotientRel_def.mpr <| by
          rw [← smul_sub]
          exact smul_mem_twoSidedIdeal I c (TwoSidedIdeal.quotientRel_def.mp hab)
        one_smul := fun x ↦ Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (one_smul k a)
        mul_smul := fun c₁ c₂ x ↦
          Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (mul_smul c₁ c₂ a)
        smul_zero := fun c ↦ congrArg Quotient.mk'' (smul_zero c)
        smul_add := fun c x y ↦
          Quotient.inductionOn₂ x y fun a b ↦ congrArg Quotient.mk'' (smul_add c a b)
        add_smul := fun c₁ c₂ x ↦
          Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (add_smul c₁ c₂ a)
        zero_smul := fun x ↦
          Quotient.inductionOn x fun a ↦ congrArg Quotient.mk'' (zero_smul k a) }
    let _tower : IsScalarTower k (RowFiniteLeavittPathAlgebra k V ⧸ I)
        (RowFiniteLeavittPathAlgebra k V ⧸ I) :=
      ⟨fun c x y ↦
        Quotient.inductionOn₂ x y fun a b ↦ congrArg Quotient.mk'' (smul_mul_assoc c a b)⟩
    let _comm : SMulCommClass k (RowFiniteLeavittPathAlgebra k V ⧸ I)
        (RowFiniteLeavittPathAlgebra k V ⧸ I) :=
      ⟨fun c x y ↦ Quotient.inductionOn₂ x y fun a b ↦
        congrArg Quotient.mk'' (mul_smul_comm c a b).symm⟩
    let qmk : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] (RowFiniteLeavittPathAlgebra k V ⧸ I) :=
      { TwoSidedIdeal.Quotient.mk I with
        map_smul' := fun _ _ ↦ by
          change TwoSidedIdeal.Quotient.mk I _ = _ • TwoSidedIdeal.Quotient.mk I _
          simp only [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; rfl }
    let ψ : RowFiniteLeavittPathAlgebra k (HereditaryCompl (H : Set V)) →ₙₐ[k]
        (RowFiniteLeavittPathAlgebra k V ⧸ I) :=
      lift (vp := fun u ↦ qmk (vertex u.val))
        (ep := fun a b e ↦ qmk (arrow (a := a.val) (b := b.val) e))
        (gp := fun a b e ↦ qmk (ghost (a := a.val) (b := b.val) e))
        (h_idem := fun u ↦ by rw [← map_mul, vertex_mul_self])
        (h_orth := fun _ _ h ↦ by
          rw [← map_mul, vertex_mul_vertex_of_ne (fun heq ↦ h (HereditaryCompl.ext heq)), map_zero])
        (h_ve := fun _ _ e ↦ by rw [← map_mul, vertex_mul_arrow])
        (h_ev := fun _ _ e ↦ by rw [← map_mul, arrow_mul_vertex])
        (h_vg := fun _ _ e ↦ by rw [← map_mul, vertex_mul_ghost])
        (h_gv := fun _ _ e ↦ by rw [← map_mul, ghost_mul_vertex])
        (h_ck1_diag := fun _ _ e ↦ by rw [← map_mul, ghost_mul_arrow_self])
        (h_ck1_off := fun _ x y hxy ↦ by
          rw [← map_mul, ghost_mul_arrow_of_ne (x := ⟨x.1.val, x.2⟩) (y := ⟨y.1.val, y.2⟩)
            (fun h ↦ hxy (HereditaryCompl.starEmbedding _ |>.injective h)), map_zero])
        (h_ck2 := fun u hu ↦ by
          classical
          have hu_ne : Nonempty (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).1
          have hu_amb : IsRegularVertex u.val :=
            (isRegularVertex_hereditaryCompl_iff hrow H.isSaturatedSet u).mp hu
          rw [← sum_arrow_mul_ghost (k := k) hu_amb, map_sum]
          let S_amb :=
            (@Set.finite_univ (Star u.val) (isRegularVertex_iff_nonempty_star.mp hu_amb).2).toFinset
          have hfilt : (∑ x ∈ S_amb, qmk (arrow x.2 * ghost x.2)) =
              ∑ x ∈ S_amb.filter (fun x ↦ x.1 ∉ H), qmk (arrow x.2 * ghost x.2) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnot ↦ ?_
            have hxH : x.1 ∈ H := by
              by_contra hx; exact hnot (Finset.mem_filter.mpr ⟨by simp [S_amb], hx⟩)
            change TwoSidedIdeal.Quotient.mk I _ = 0
            rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← arrow_mul_vertex x.2, mul_assoc]
            exact TwoSidedIdeal.mul_mem_left I _ _
              (TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.subset_span ⟨x.1, hxH, rfl⟩))
          rw [hfilt]
          refine Finset.sum_nbij' (fun y : Star u ↦ (⟨y.1.val, y.2⟩ : Star u.val))
            (fun x : Star u.val ↦
              if hx : x.1 ∈ H then Classical.choice hu_ne else ⟨⟨x.1, hx⟩, x.2⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro y _; exact Finset.mem_filter.mpr ⟨by simp [S_amb], y.1.notMem⟩
          · intro _ _; simp
          · intro y _; exact dite_eq_right (show y.1.val ∉ H from y.1.notMem)
          · intro x hx
            have hxnot : x.1 ∉ H := (Finset.mem_filter.mp hx).2
            rw [dite_eq_right hxnot]
          · intro y _; exact (map_mul qmk _ _).symm)
    have hcomp : ψ.comp (hereditaryQuotientHom k H) = qmk := by
      apply hom_ext
      · intro u
        rw [NonUnitalAlgHom.comp_apply]
        by_cases hu : u ∈ H
        · rw [hereditaryQuotientHom_vertex_of_mem k H hu, map_zero]
          symm; change TwoSidedIdeal.Quotient.mk I _ = 0
          exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
            (TwoSidedIdeal.subset_span ⟨u, hu, rfl⟩)
        · rw [hereditaryQuotientHom_vertex_of_notMem k H hu]
          exact lift_vertex ..
      · intro a b e
        rw [NonUnitalAlgHom.comp_apply]
        by_cases ha : a ∈ H
        · have h0 : hereditaryQuotientHom k H (arrow e) = 0 := by
            rw [← vertex_mul_arrow e, map_mul, hereditaryQuotientHom_vertex_of_mem k H ha, zero_mul]
          rw [h0, map_zero]; symm
          change TwoSidedIdeal.Quotient.mk I _ = 0
          rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← vertex_mul_arrow e]
          exact TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.subset_span ⟨a, ha, rfl⟩)
        · by_cases hb : b ∈ H
          · have h0 : hereditaryQuotientHom k H (arrow e) = 0 := by
              rw [← arrow_mul_vertex e, map_mul, hereditaryQuotientHom_vertex_of_mem k H hb,
                mul_zero]
            rw [h0, map_zero]; symm
            change TwoSidedIdeal.Quotient.mk I _ = 0
            rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← arrow_mul_vertex e]
            exact TwoSidedIdeal.mul_mem_left I _ _ (TwoSidedIdeal.subset_span ⟨b, hb, rfl⟩)
          · rw [hereditaryQuotientHom_arrow_of_notMem k H
              (a := (⟨a, ha⟩ : HereditaryCompl (H : Set V)))
              (b := (⟨b, hb⟩ : HereditaryCompl (H : Set V))) e]
            exact lift_arrow ..
      · intro a b e
        rw [NonUnitalAlgHom.comp_apply]
        by_cases ha : a ∈ H
        · have h0 : hereditaryQuotientHom k H (ghost e) = 0 := by
            rw [← ghost_mul_vertex e, map_mul, hereditaryQuotientHom_vertex_of_mem k H ha, mul_zero]
          rw [h0, map_zero]; symm
          change TwoSidedIdeal.Quotient.mk I _ = 0
          rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← ghost_mul_vertex e]
          exact TwoSidedIdeal.mul_mem_left I _ _ (TwoSidedIdeal.subset_span ⟨a, ha, rfl⟩)
        · by_cases hb : b ∈ H
          · have h0 : hereditaryQuotientHom k H (ghost e) = 0 := by
              rw [← vertex_mul_ghost e, map_mul, hereditaryQuotientHom_vertex_of_mem k H hb,
                zero_mul]
            rw [h0, map_zero]; symm
            change TwoSidedIdeal.Quotient.mk I _ = 0
            rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← vertex_mul_ghost e]
            exact TwoSidedIdeal.mul_mem_right I _ _ (TwoSidedIdeal.subset_span ⟨b, hb, rfl⟩)
          · rw [hereditaryQuotientHom_ghost_of_notMem k H
              (a := (⟨a, ha⟩ : HereditaryCompl (H : Set V)))
              (b := (⟨b, hb⟩ : HereditaryCompl (H : Set V))) e]
            exact lift_ghost ..
    have hq : qmk x = 0 := by
      rw [← hcomp, NonUnitalAlgHom.comp_apply, hx0, map_zero]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hq
  · intro hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem _ hy =>
      rcases hy with ⟨u, hu, rfl⟩
      exact hereditaryQuotientHom_vertex_of_mem k H hu
    | zero => exact map_zero _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | neg _ _ ih => rw [map_neg, ih, neg_zero]
    | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
    | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]

end QuotientHom

end RowFiniteLeavittPathAlgebra

end Quiver
