module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity

import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRegularValue
import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarConnelly
import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarRigidityConnectivity
import PaperLib.Combinatorics.FrameworkGlobalRigidity.Hendrickson
import PaperLib.Combinatorics.FrameworkGlobalRigidity.PinnedCrossField
import PaperLib.Combinatorics.FrameworkGlobalRigidity.CompactPeriodicFlow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Planar Asimow–Roth Infinitesimal Rigidity and Hendrickson's Redundant Rigidity Theorem

Proves that every globally rigid generic framework in $\mathbb{R}^2$ on at least $4$ vertices is
infinitesimally rigid (Asimow–Roth) and has a redundantly $2$-rigid underlying graph
(Hendrickson 1992).

## Main declarations

* `EuclideanGeometry.isInfinitesimallyRigid_of_isGloballyRigid_planar`
* `EuclideanGeometry.isRedundantlyRigidGraph_of_isGloballyRigid_planar`
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix NNReal Topology
open EuclideanSpace SimpleGraph

namespace EuclideanGeometry

/-! ### 3. Part 1: Planar Asimow–Roth Infinitesimal Rigidity -/

section AsimowRoth

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: pad a linearly independent family of rows in `PinCoord a b → ℝ` of size `≤ 2n - 5`
with coordinate variables `MvPolynomial.X` to reach size `2n - 5` while preserving row
independence. -/
private lemma exists_padded_family {a b : V} (hab : a ≠ b) (hV : 4 ≤ Fintype.card V)
    (p : V → EuclideanSpace ℝ (Fin 2)) (B : Finset (Sym2 V))
    (hB_le : B.card ≤ 2 * Fintype.card V - 5)
    (hli : LinearIndependent ℝ (jacMat p a b (fun e : B ↦ planarEdgePoly e.val)
      (unpinCfg p a b)).row) :
    ∃ (S : Finset (PinCoord a b)), B.card + S.card = 2 * Fintype.card V - 5 ∧
      LinearIndependent ℝ (jacMat p a b
        (Sum.elim (fun e : B ↦ planarEdgePoly e.val)
          (fun j : S ↦ MvPolynomial.X (j.val.1.val, j.val.2)))
        (unpinCfg p a b)).row := by
  have hcc := card_pinCoord hab
  -- Induct on the deficit `k = (2 * Fintype.card V - 5) - B.card`.
  suffices h : ∀ k : ℕ, B.card + k ≤ 2 * Fintype.card V - 5 →
      ∃ S : Finset (PinCoord a b), S.card = k ∧
        LinearIndependent ℝ (jacMat p a b
          (Sum.elim (fun e : B ↦ planarEdgePoly e.val)
            (fun j : S ↦ MvPolynomial.X (j.val.1.val, j.val.2)))
          (unpinCfg p a b)).row by
    obtain ⟨S, hSc, hSli⟩ := h (2 * Fintype.card V - 5 - B.card) (by omega)
    exact ⟨S, by omega, hSli⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, rfl, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    rcases r with e | ⟨j, hj⟩
    · refine Fintype.linearIndependent_iff.mp hli (fun e ↦ c (Sum.inl e)) ?_ e
      ext x
      have hx := congr_fun hc x
      simpa [Fintype.sum_sum_type, jacMat_apply] using hx
    · exact (Finset.notMem_empty j hj).elim
  | succ k ih =>
    intro hk
    obtain ⟨S, hSc, hSli⟩ := ih (by omega)
    let rowS : B ⊕ S → (PinCoord a b → ℝ) := (jacMat p a b
      (Sum.elim (fun e : B ↦ planarEdgePoly e.val)
        (fun j : S ↦ MvPolynomial.X (j.val.1.val, j.val.2)))
      (unpinCfg p a b)).row
    have hspan_ne : Submodule.span ℝ (Set.range rowS) ≠ ⊤ := by
      intro htop
      have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range rowS)) =
          Module.finrank ℝ (⊤ : Submodule ℝ (PinCoord a b → ℝ)) := by rw [htop]
      rw [finrank_top, Module.finrank_pi, finrank_span_eq_card hSli, Fintype.card_sum,
        Fintype.card_coe, Fintype.card_coe, hSc] at hfr
      omega
    have hex_j : ∃ j₀ : PinCoord a b,
        (Pi.single j₀ (1 : ℝ) : PinCoord a b → ℝ) ∉ Submodule.span ℝ (Set.range rowS) := by
      by_contra hall
      push Not at hall
      apply hspan_ne
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ j : PinCoord a b, v j • (Pi.single j (1 : ℝ) : PinCoord a b → ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hall j)
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hj₀_notMem : j₀ ∉ S := by
      intro hmem
      apply hj₀
      apply Submodule.subset_span
      refine ⟨Sum.inr ⟨j₀, hmem⟩, ?_⟩
      ext x
      simp only [rowS, Matrix.row_apply, jacMat_apply, Sum.elim_inr,
        MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : x = j₀
      · subst h; simp
      · have hne : (j₀.1.val, j₀.2) ≠ (x.1.val, x.2) := fun heq ↦
          h (Prod.ext (Subtype.ext (congrArg Prod.fst heq).symm) (congrArg Prod.snd heq).symm)
        simp [h, hne]
    refine ⟨insert j₀ S, by rw [Finset.card_insert_of_notMem hj₀_notMem, hSc], ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow_j₀ : (jacMat p a b
        (Sum.elim (fun e : B ↦ planarEdgePoly e.val)
          (fun j : ↥(insert j₀ S) ↦ MvPolynomial.X (j.val.1.val, j.val.2)))
        (unpinCfg p a b)).row (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩) =
        Pi.single j₀ (1 : ℝ) := by
      ext x
      simp only [Matrix.row_apply, jacMat_apply, Sum.elim_inr, MvPolynomial.pderiv_X,
        Pi.single_apply]
      by_cases h : x = j₀
      · subst h; simp
      · have hne : (j₀.1.val, j₀.2) ≠ (x.1.val, x.2) := fun heq ↦
          h (Prod.ext (Subtype.ext (congrArg Prod.fst heq).symm) (congrArg Prod.snd heq).symm)
        simp [h, hne]
    let cRest : B ⊕ S → ℝ := Sum.elim (fun e ↦ c (Sum.inl e))
      (fun j ↦ c (Sum.inr ⟨j.val, Finset.mem_insert_of_mem j.property⟩))
    let eIns : ↥(insert j₀ S) ≃ Option S :=
      { toFun := fun j ↦
          if h : j.val = j₀ then none
          else some ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩
        invFun := Option.elim' ⟨j₀, Finset.mem_insert_self j₀ S⟩
          (fun j ↦ ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
        left_inv := fun j ↦ by
          by_cases h : j.val = j₀
          · simp [h, Subtype.ext_iff]
          · simp [h]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some j =>
            have hj : j.val ≠ j₀ := fun h ↦ hj₀_notMem (h ▸ j.property)
            simp [hj] }
    have hsplit : ∑ r : B ⊕ S, cRest r • rowS r +
        c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩) • (Pi.single j₀ (1 : ℝ) : PinCoord a b → ℝ) =
        0 := by
      rw [← hc, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hS_sum : ∑ j : ↥(insert j₀ S),
          c (Sum.inr j) • (jacMat p a b
            (Sum.elim (fun e : B ↦ planarEdgePoly e.val)
              (fun j : ↥(insert j₀ S) ↦ MvPolynomial.X (j.val.1.val, j.val.2)))
            (unpinCfg p a b)).row (Sum.inr j) =
          c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩) • (Pi.single j₀ (1 : ℝ)) +
          ∑ j : S, c (Sum.inr ⟨j.val, Finset.mem_insert_of_mem j.property⟩) • rowS (Sum.inr j) := by
        rw [← eIns.symm.sum_comp, Fintype.sum_option]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
        · simpa [eIns] using congrArg (c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩) • ·) hrow_j₀
        · rfl
      have hinl : ∀ e : B, (jacMat p a b
          (Sum.elim (fun e : B ↦ planarEdgePoly e.val)
            (fun j : ↥(insert j₀ S) ↦ MvPolynomial.X (j.val.1.val, j.val.2)))
          (unpinCfg p a b)).row (Sum.inl e) = rowS (Sum.inl e) := fun _ ↦ rfl
      rw [hS_sum]
      simp only [cRest, Sum.elim_inl, Sum.elim_inr, hinl]
      abel
    have hc_j₀ : c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩) = 0 := by
      by_contra hne
      apply hj₀
      have hsing : (Pi.single j₀ (1 : ℝ) : PinCoord a b → ℝ) =
          ∑ r : B ⊕ S,
            (-(c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩))⁻¹ * cRest r) • rowS r := by
        ext x
        have hx := congr_fun hsplit x
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hx ⊢
        simp only [mul_assoc, ← Finset.mul_sum]
        have h1 : c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩) *
            (Pi.single j₀ (1 : ℝ) : PinCoord a b → ℝ) x =
            -(∑ r : B ⊕ S, cRest r * rowS r x) := by linarith
        calc (Pi.single j₀ (1 : ℝ) : PinCoord a b → ℝ) x
            = (c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩))⁻¹ *
                (c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩) *
                  (Pi.single j₀ (1 : ℝ) : PinCoord a b → ℝ) x) := by field_simp [hne]
          _ = -(c (Sum.inr ⟨j₀, Finset.mem_insert_self j₀ S⟩))⁻¹ *
                ∑ r : B ⊕ S, cRest r * rowS r x := by rw [h1]; ring
      rw [hsing]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [hc_j₀, zero_smul, add_zero] at hsplit
    have hcRest0 := Fintype.linearIndependent_iff.mp hSli cRest hsplit
    intro r
    rcases r with e | j
    · exact hcRest0 (Sum.inl e)
    · by_cases hj : j.val = j₀
      · have heq : j = ⟨j₀, Finset.mem_insert_self j₀ S⟩ := Subtype.ext hj
        rw [heq]; exact hc_j₀
      · have hjS : j.val ∈ S := (Finset.mem_insert.mp j.property).resolve_left hj
        exact hcRest0 (Sum.inr ⟨j.val, hjS⟩)

omit [Fintype V] [DecidableEq V] in
/-- Every edge in a graph `H` has its full `V × Fin 2` gradient at generic `p` in the row span of
the pinned family `(X_a, X_b, (planarEdgePoly e)_{e ∈ B})` whenever `insert s(a, b) B` is a basis
of `H.rigidityMatroid 2`. -/
private lemma gradFull_mem_span_pinned_of_isBase [Finite V] {H : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsGenericConfig p) {a b : V} (hab : a ≠ b)
    {B : Finset (Sym2 V)} (habB : s(a, b) ∉ B)
    (hB₀ : (H.rigidityMatroid 2).IsBase (insert s(a, b) (B : Set (Sym2 V))))
    {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (fun x : V × Fin 2 ↦
        (MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (planarEdgePoly e)) : ℝ)) ∈
      Submodule.span ℝ (Set.range (Matrix.of fun (i : (Bool × Fin 2) ⊕ B) (x : V × Fin 2) ↦
        (MvPolynomial.aeval (flatConfig p)
          (MvPolynomial.pderiv x (pinnedFamily a b (fun f : B ↦ planarEdgePoly f.val) i)) : ℝ)).row)
    := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hrow_span : undirectedRigidityRow p e ∈
      Submodule.span ℝ (undirectedRigidityRow p '' insert s(a, b) (B : Set (Sym2 V))) := by
    by_cases hmem : e ∈ insert s(a, b) (B : Set (Sym2 V))
    · exact Submodule.subset_span ⟨e, hmem, rfl⟩
    · have hnotind : ¬ (H.rigidityMatroid 2).Indep
          (insert e (insert s(a, b) (B : Set (Sym2 V)))) := by
        intro hind
        have heq := hB₀.eq_of_subset_indep hind (Set.subset_insert _ _)
        exact hmem (heq ▸ Set.mem_insert e _)
      have hnotli : ¬ LinearIndepOn ℝ (undirectedRigidityRow p)
          (insert e (insert s(a, b) (B : Set (Sym2 V)))) := by
        intro hli
        apply hnotind
        rw [rigidityMatroid_indep_iff_of_isGenericConfig H hp]
        exact ⟨Set.insert_subset he hB₀.subset_ground, hli⟩
      have hliB : LinearIndepOn ℝ (undirectedRigidityRow p)
          (insert s(a, b) (B : Set (Sym2 V))) :=
        ((rigidityMatroid_indep_iff_of_isGenericConfig H hp).mp hB₀.indep).2
      by_contra hnotmem
      exact hnotli (linearIndepOn_insert hmem |>.mpr ⟨hliB, hnotmem⟩)
  -- Express `undirectedRigidityRow p e` as a finite linear combination over `insert s(a, b) B`
  have himg_eq : undirectedRigidityRow p '' insert s(a, b) (B : Set (Sym2 V)) =
      Set.range (fun f : ↥(insert s(a, b) B) ↦ undirectedRigidityRow p f.val) := by
    ext v
    simp only [Set.mem_image, Set.mem_range, Subtype.exists, Finset.mem_insert,
      Finset.mem_coe, Set.mem_insert_iff, exists_prop]
  rw [himg_eq, Submodule.mem_span_range_iff_exists_fun ℝ] at hrow_span
  obtain ⟨c, hc⟩ := hrow_span
  -- Convert `undirectedRigidityRow` identity into full gradient identity via `sum_aeval_pderiv`
  have hgrad_eq : (fun x : V × Fin 2 ↦
      (MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (planarEdgePoly e)) : ℝ)) =
      ∑ f : ↥(insert s(a, b) B), c f • (fun x : V × Fin 2 ↦
        (MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x
            (planarEdgePoly f.val)) : ℝ)) := by
    ext x
    rcases x with ⟨v, k⟩
    let u : V → EuclideanSpace ℝ (Fin 2) := fun w ↦
      if w = v then WithLp.toLp 2 (Pi.single k 1) else 0
    have hflat_u : ∀ y : V × Fin 2, flatConfig u y = if y = (v, k) then 1 else 0 := fun y ↦ by
      rcases y with ⟨w, l⟩
      by_cases hw : w = v
      · subst hw; simp [flatConfig_apply, u, eq_comm]
      · simp [flatConfig_apply, u, hw]
    have hgrad_pt : ∀ g : Sym2 V,
        (MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv (v, k) (planarEdgePoly g)) : ℝ) =
        2 * undirectedRigidityRow p g u := fun g ↦ by
      rw [← sum_aeval_pderiv_planarEdgePoly p u g, Finset.sum_eq_single (v, k)]
      · simp [hflat_u]
      · intro y _ hy; simp [hflat_u, hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgrad_pt]
    have hcu := congrArg (fun L : (V → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ ↦ L u) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hcu
    rw [← hcu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hgrad_eq]
  refine Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ ?_
  by_cases hf : f.val = s(a, b)
  · rw [hf]
    -- The gradient of `planarEdgePoly s(a, b)` is supported on `{a, b} × Fin 2`.
    have hsup : (fun x : V × Fin 2 ↦
        (MvPolynomial.aeval (flatConfig p) (MvPolynomial.pderiv x (planarEdgePoly s(a, b))) : ℝ)) =
        ∑ bk : Bool × Fin 2,
          (MvPolynomial.aeval (flatConfig p)
            (MvPolynomial.pderiv (if bk.1 then b else a, bk.2) (planarEdgePoly s(a, b))) : ℝ) •
          (Matrix.of fun (i : (Bool × Fin 2) ⊕ B) (x : V × Fin 2) ↦
            (MvPolynomial.aeval (flatConfig p)
              (MvPolynomial.pderiv x
                (pinnedFamily a b (fun g : B ↦ planarEdgePoly g.val) i)) : ℝ)).row
            (Sum.inl bk) := by
      ext x
      rcases x with ⟨v, k⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.of_apply,
        pinnedFamily_inl, MvPolynomial.pderiv_X]
      by_cases hva : v = a
      · subst hva
        rw [Finset.sum_eq_single (false, k)]
        · simp
        · intro bk _ hne
          have hne' : (v, k) ≠ (if bk.1 then b else v, bk.2) := by
            intro h
            apply hne
            rcases bk with ⟨flag, l⟩
            cases flag
            · exact Prod.ext rfl (congrArg Prod.snd h).symm
            · exact (hab (congrArg Prod.fst h)).elim
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hvb : v = b
        · subst hvb
          rw [Finset.sum_eq_single (true, k)]
          · simp
          · intro bk _ hne
            have hne' : (v, k) ≠ (if bk.1 then v else a, bk.2) := by
              intro h
              apply hne
              rcases bk with ⟨flag, l⟩
              cases flag
              · exact (hab (congrArg Prod.fst h).symm).elim
              · exact Prod.ext rfl (congrArg Prod.snd h).symm
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · trans (0 : ℝ)
          · rw [planarEdgePoly_mk]
            have hpx : ∀ l : Fin 2, MvPolynomial.pderiv (v, k)
                ((MvPolynomial.X (a, l) - MvPolynomial.X (b, l) :
                  MvPolynomial (V × Fin 2) ℚ) ^ 2) = 0 := fun l ↦ by
              have h1 : (v, k) ≠ (a, l) := fun h ↦ hva (congrArg Prod.fst h)
              have h2 : (v, k) ≠ (b, l) := fun h ↦ hvb (congrArg Prod.fst h)
              simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, h1.symm, h2.symm]
            rw [map_add, hpx 0, hpx 1, add_zero, map_zero]
          · symm
            refine Finset.sum_eq_zero fun bk _ ↦ ?_
            have hne : (v, k) ≠ (if bk.1 then b else a, bk.2) := by
              intro h
              rcases bk with ⟨flag, l⟩
              cases flag
              · exact hva (congrArg Prod.fst h)
              · exact hvb (congrArg Prod.fst h)
            simp [hne]
    rw [hsup]
    exact Submodule.sum_mem _ fun bk _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Sum.inl bk, rfl⟩)
  · have hfB : f.val ∈ B := (Finset.mem_insert.mp f.property).resolve_left hf
    exact Submodule.subset_span ⟨Sum.inr ⟨f.val, hfB⟩, by ext x; simp [pinnedFamily_inr]⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper: extract a basis of `H.rigidityMatroid 2` containing a given edge `s(a, b) ∈ H.edgeSet`,
written as `insert s(a, b) B` with `s(a, b) ∉ B` and `B.card + 1 = H.rigidityRank 2`. -/
private lemma exists_isBase_insert_edge [Finite V] {H : SimpleGraph V} {a b : V}
    (habH : H.Adj a b) :
    ∃ B : Finset (Sym2 V), s(a, b) ∉ B ∧
      (H.rigidityMatroid 2).IsBase (insert s(a, b) (B : Set (Sym2 V))) ∧
      B.card + 1 = H.rigidityRank 2 := by
  classical
  have heH : s(a, b) ∈ (H.rigidityMatroid 2).E := by
    rw [H.rigidityMatroid_ground 2]; exact H.mem_edgeSet.mpr habH
  have hind : (H.rigidityMatroid 2).Indep {s(a, b)} := by
    rw [Matroid.indep_singleton]
    exact ⟨not_isLoop_rigidityMatroid_two s(a, b), heH⟩
  obtain ⟨B₀, hB₀_base, hsub⟩ := hind.exists_isBase_superset
  have hB₀_fin : B₀.Finite := Set.toFinite B₀
  let B : Finset (Sym2 V) := hB₀_fin.toFinset.erase s(a, b)
  have habB : s(a, b) ∉ B := Finset.notMem_erase s(a, b) _
  have hab_mem : s(a, b) ∈ B₀ := hsub (Set.mem_singleton _)
  have hB₀_eq : insert s(a, b) (B : Set (Sym2 V)) = B₀ := by
    ext e
    simp only [Set.mem_insert_iff, Finset.mem_coe, B, Finset.mem_erase, Set.Finite.mem_toFinset]
    constructor
    · rintro (rfl | ⟨_, he⟩)
      · exact hab_mem
      · exact he
    · intro he
      by_cases h : e = s(a, b)
      · exact Or.inl h
      · exact Or.inr ⟨h, he⟩
  have hcard : B.card + 1 = H.rigidityRank 2 := by
    have h1 : (insert s(a, b) B).card = B.card + 1 := Finset.card_insert_of_notMem habB
    have h2 : ((insert s(a, b) B : Finset (Sym2 V)) : Set (Sym2 V)) = B₀ := by
      simpa using hB₀_eq
    have h3 : (H.rigidityMatroid 2).eRank = B₀.encard := hB₀_base.encard_eq_eRank.symm
    rw [← h2, Set.encard_coe_eq_coe_finsetCard] at h3
    have h4 : H.rigidityRank 2 = (H.rigidityMatroid 2).rank := H.rigidityRank_def 2
    rw [h4, Matroid.rank_def, h3, ENat.toNat_natCast, h1]
  exact ⟨B, habB, hB₀_eq ▸ hB₀_base, hcard⟩


omit [DecidableEq V] in
/-- **Planar Asimow–Roth Theorem**: a globally rigid generic framework in `ℝ²` on at least `4`
vertices is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_of_isGloballyRigid_planar
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) (hglob : IsGloballyRigid G p) :
    IsInfinitesimallyRigid G p := by
  classical
  rw [isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig G (by omega) hp]
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [hch]
  by_contra hne
  have hle : G.rigidityRank 2 + 3 ≤ 2 * Fintype.card V := by
    have h := G.rigidityRank_add_choose_le (d := 2) (by omega)
    rwa [hch] at h
  have hlt : G.rigidityRank 2 ≤ 2 * Fintype.card V - 4 := by omega
  have h3 : G.IsVertexConnected 3 :=
    hglob.isVertexConnected (d := 2) (by decide) hV hp.inGeneralPosition
  have hconn : G.Connected := h3.connected (by decide)
  obtain ⟨a, b, habG⟩ : ∃ a b : V, G.Adj a b := by
    obtain ⟨a⟩ := hconn.nonempty
    obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
    obtain ⟨w⟩ := hconn a b
    cases w with
    | nil => exact (hba rfl).elim
    | @cons _ c _ hac _ => exact ⟨a, c, hac⟩
  have hab : a ≠ b := habG.ne
  have hpab : p a ≠ p b := hp.injective (by decide) |>.ne hab
  obtain ⟨B, habB, hB₀, hBcard⟩ := exists_isBase_insert_edge habG
  have hB_le : B.card ≤ 2 * Fintype.card V - 5 := by omega
  have hliB_full := pinning_jacobian_linearIndependent p hpab (B : Set (Sym2 V)) habB
    ((rigidityMatroid_indep_iff_of_isGenericConfig G hp).mp hB₀.indep).2
  have hliB_pin : LinearIndependent ℝ
      (jacMat p a b (fun e : B ↦ planarEdgePoly e.val) (unpinCfg p a b)).row := by
    rw [linearIndependent_jacMat_iff_pinned p hab, flatPin_unpinCfg]
    exact hliB_full
  obtain ⟨S, hBS_card, hliBS⟩ := exists_padded_family hab hV p B hB_le hliB_pin
  let Q : B ⊕ S → MvPolynomial (V × Fin 2) ℚ :=
    Sum.elim (fun e : B ↦ planarEdgePoly e.val) (fun j : S ↦ MvPolynomial.X (j.val.1.val, j.val.2))
  have hcard_eq : Fintype.card (PinCoord a b) = Fintype.card (Option (B ⊕ S)) := by
    have hcc := card_pinCoord hab
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    omega
  let κ : PinCoord a b ≃ Option (B ⊕ S) := Fintype.equivOfCardEq hcard_eq
  let X : (PinCoord a b → ℝ) → (PinCoord a b → ℝ) := fun z ↦ crossVec κ (jacMat p a b Q z)
  have hX_smooth : ContDiff ℝ (⊤ : ℕ∞) X := contDiff_crossVec_jacMat p a b κ Q
  have hX_z₀_ne : X (unpinCfg p a b) ≠ 0 := crossVec_ne_zero_of_linearIndependent κ hliBS
  -- Every edge gradient is orthogonal to `X z` identically
  have horth : ∀ e ∈ G.edgeSet, ∀ z : PinCoord a b → ℝ,
      X z ⬝ᵥ gradPin p a b (planarEdgePoly e) z = 0 := fun e he z ↦ by
    apply crossVec_dotProduct_gradPin_eq_zero hp hab κ Q (planarEdgePoly e)
    have hB_mem := gradFull_mem_span_pinned_of_isBase hp hab habB hB₀ he
    refine Submodule.span_mono ?_ hB_mem
    rintro _ ⟨i, rfl⟩
    rcases i with bk | f
    · exact ⟨Sum.inl bk, by ext x; simp [pinnedFamily_inl, Q]⟩
    · exact ⟨Sum.inr (Sum.inl f), by ext x; simp [pinnedFamily_inr, Q]⟩
  -- Local integral curve of `X` starting at `z₀ = unpinCfg p a b`
  obtain ⟨γ, hγ0, ε, hε_pos, hγ_deriv⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (hX_smooth.contDiffAt.of_le (by simp)) (x₀ := unpinCfg p a b) 0
  simp only [zero_sub, zero_add] at hγ_deriv
  have hγ_equiv : ∀ t ∈ Set.Ioo (-ε) ε, AreFrameworkEquivalent G p (pinCfg p a b (γ t)) := by
    intro t ht
    rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
    intro u v huv
    let φ : ℝ → ℝ := fun s ↦
      MvPolynomial.aeval (flatPin p a b (γ s)) (planarEdgePoly s(u, v))
    have hφ_deriv : ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt φ 0 s := fun s hs ↦ by
      have hd := hasDerivAt_aeval_flatPin_comp p hab (planarEdgePoly s(u, v)) (hγ_deriv s hs)
      rwa [horth s(u, v) (G.mem_edgeSet.mpr huv) (γ s)] at hd
    have hφ_const : φ t = φ 0 := by
      have hconv : Convex ℝ (Set.Ioo (-ε) ε) := convex_Ioo (-ε) ε
      exact hconv.is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hφ_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs)
            (hφ_deriv s hs).differentiableAt, (hφ_deriv s hs).hasFDerivAt.fderiv]
          simp) ht ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩
    have h0 : φ 0 = ‖p u - p v‖ ^ 2 := by
      simp only [φ, hγ0, flatPin_unpinCfg, aeval_planarEdgePoly]
    have ht' : φ t = ‖pinCfg p a b (γ t) u - pinCfg p a b (γ t) v‖ ^ 2 := by
      simp only [φ, flatPin_def, aeval_planarEdgePoly]
    linarith
  have hγ_pair : ∀ t ∈ Set.Ioo (-ε) ε,
      γ t = unpinCfg p a b ∨ γ t = reflectPin p a b (unpinCfg p a b) := fun t ht ↦
    eq_or_eq_reflectPin_of_areFrameworkCongruent hp.inGeneralPosition (by omega) hab
      (hglob _ (hγ_equiv t ht))
  -- Since `γ` is continuous and `reflectPin (unpinCfg p a b) ≠ unpinCfg p a b`, `γ t = z₀` near `0`
  have hγ_cont0 : ContinuousAt γ 0 :=
    (hγ_deriv 0 ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩).continuousAt
  have hne_ref := reflectPin_unpinCfg_ne hp.inGeneralPosition (by omega) hab
  have hdist_pos : 0 < dist (unpinCfg p a b) (reflectPin p a b (unpinCfg p a b)) :=
    dist_pos.mpr hne_ref.symm
  have hev_ball : ∀ᶠ t in 𝓝 (0 : ℝ),
      γ t ∈ Metric.ball (unpinCfg p a b)
        (dist (unpinCfg p a b) (reflectPin p a b (unpinCfg p a b))) :=
    hγ_cont0.eventually (by rw [hγ0]; exact Metric.ball_mem_nhds _ hdist_pos)
  have hev_Ioo : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Ioo (-ε) ε :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩
  have hev_const : γ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ unpinCfg p a b := by
    filter_upwards [hev_ball, hev_Ioo] with t hball hIoo
    rcases hγ_pair t hIoo with h1 | h2
    · exact h1
    · exfalso
      rw [h2, Metric.mem_ball, dist_comm] at hball
      exact lt_irrefl _ hball
  have hderiv0 : HasDerivAt γ 0 0 :=
    (hasDerivAt_const (0 : ℝ) (unpinCfg p a b)).congr_of_eventuallyEq hev_const
  exact hX_z₀_ne (by
    have hu := (hγ_deriv 0 ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩).unique hderiv0
    rwa [hγ0] at hu)

end AsimowRoth

/-! ### 5. Part 2: Hendrickson's Redundant Rigidity Theorem (Planar) -/

section HendricksonRedundant

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Deleting a single edge from a `3`-vertex-connected graph on `≥ 4` vertices leaves a connected
graph. -/
private lemma connected_deleteEdges_singleton_of_isVertexConnected_three
    {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (h3 : G.IsVertexConnected 3) (e : Sym2 V) :
    (G.deleteEdges {e}).Connected := by
  classical
  induction e using Sym2.inductionOn with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have heq : G.deleteEdges {s(u, u)} = G := by
        ext a b
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro hab heq
        have hu1 : a = u := by
          have : a ∈ s(u, u) := heq ▸ Sym2.mem_mk_left a b
          simpa using this
        have hu2 : b = u := by
          have : b ∈ s(u, u) := heq ▸ Sym2.mem_mk_right a b
          simpa using this
        exact hab.ne (hu1.trans hu2.symm)
      rw [heq]
      exact h3.connected (by decide)
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hreach_avoid : ∀ a b w : V, (w = u ∨ w = v) → a ≠ w → b ≠ w →
          (G.deleteEdges {s(u, v)}).Reachable a b := fun a b w hw haw hbw ↦ by
        have hpre := (SimpleGraph.isVertexConnected_iff.mp h3).2
          (s := ({w} : Set V)) (by simp)
        obtain ⟨p⟩ := hpre ⟨a, by simpa using haw⟩ ⟨b, by simpa using hbw⟩
        refine ⟨p.map ⟨Subtype.val, fun {c d} hcd ↦ ?_⟩⟩
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hcd, ?_⟩
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        have hc : c.val ≠ w := c.property
        have hd : d.val ≠ w := d.property
        rcases hw with rfl | rfl
        · have hwm : w ∈ s(c.val, d.val) := by rw [hmem]; exact Sym2.mem_mk_left w v
          rcases Sym2.mem_iff.mp hwm with heq | heq
          · exact hc heq.symm
          · exact hd heq.symm
        · have hwm : w ∈ s(c.val, d.val) := by rw [hmem]; exact Sym2.mem_mk_right u w
          rcases Sym2.mem_iff.mp hwm with heq | heq
          · exact hc heq.symm
          · exact hd heq.symm
      have hex : ∃ z : V, z ≠ u ∧ z ≠ v := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun z _ ↦ by
          by_cases hzu : z = u
          · simp [hzu]
          · simp [hall z hzu]
        have := Finset.card_le_card hsub
        have := Finset.card_insert_le u ({v} : Finset V)
        simp only [Finset.card_univ, Finset.card_singleton] at *
        omega
      obtain ⟨z, hzu, hzv⟩ := hex
      have hall_z : ∀ x : V, (G.deleteEdges {s(u, v)}).Reachable x z := fun x ↦ by
        by_cases hxu : x ≠ u
        · exact hreach_avoid x z u (Or.inl rfl) hxu hzu
        · push Not at hxu
          exact hreach_avoid x z v (Or.inr rfl) (hxu ▸ huv) hzv
      exact SimpleGraph.Connected.mk fun x y ↦ (hall_z x).trans (hall_z y).symm

omit [Fintype V] in
/-- The pinned edge-length fiber `M_H` of a connected graph `H` is compact. -/
private lemma isCompact_fiber_of_connected [Finite V] {H : SimpleGraph V} (hconn : H.Connected)
    (p : V → EuclideanSpace ℝ (Fin 2)) {a b : V} :
    IsCompact {z : PinCoord a b → ℝ | ∀ e ∈ H.edgeSet,
      MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e) =
        MvPolynomial.aeval (flatConfig p) (planarEdgePoly e)} := by
  let _ : Fintype V := Fintype.ofFinite V
  let M : Set (PinCoord a b → ℝ) := {z | ∀ e ∈ H.edgeSet,
    MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e) =
      MvPolynomial.aeval (flatConfig p) (planarEdgePoly e)}
  have hclosed : IsClosed M := by
    have hMeq : M = ⋂ e ∈ H.edgeSet,
        {z : PinCoord a b → ℝ | MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e) =
          MvPolynomial.aeval (flatConfig p) (planarEdgePoly e)} := by
      ext z; simp [M]
    rw [hMeq]
    exact isClosed_biInter fun e _ ↦
      isClosed_eq (contDiff_aeval_flatPin p a b (planarEdgePoly e)).continuous continuous_const
  let Rmax : ℝ := ∑ x : V, ∑ y : V, ‖p x - p y‖
  have hRmax_nonneg : 0 ≤ Rmax :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hRmax_ge : ∀ x y : V, ‖p x - p y‖ ≤ Rmax := fun x y ↦ by
    have h1 : ‖p x - p y‖ ≤ ∑ y' : V, ‖p x - p y'‖ :=
      Finset.single_le_sum (f := fun y' ↦ ‖p x - p y'‖) (fun y' _ ↦ norm_nonneg _)
        (Finset.mem_univ y)
    have h2 : ∑ y' : V, ‖p x - p y'‖ ≤ Rmax :=
      Finset.single_le_sum (f := fun x' ↦ ∑ y' : V, ‖p x' - p y'‖)
        (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦ norm_nonneg _) (Finset.mem_univ x)
    exact h1.trans h2
  have hwalk_bound : ∀ {z : PinCoord a b → ℝ}, z ∈ M → ∀ {u v : V} (w : H.Walk u v),
      ‖pinCfg p a b z v - pinCfg p a b z u‖ ≤ (w.length : ℝ) * Rmax := fun {z} hz u v w ↦ by
    induction w with
    | nil => simp
    | @cons x y t hxy w ih =>
      have hstep : ‖pinCfg p a b z y - pinCfg p a b z x‖ = ‖p y - p x‖ := by
        have heq := hz s(x, y) (H.mem_edgeSet.mpr hxy)
        simp only [flatPin_def, aeval_planarEdgePoly] at heq
        have hsq : ‖pinCfg p a b z y - pinCfg p a b z x‖ ^ 2 = ‖p y - p x‖ ^ 2 := by
          rw [norm_sub_rev (pinCfg p a b z y), norm_sub_rev (p y)]; exact heq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have htri : ‖pinCfg p a b z t - pinCfg p a b z x‖ ≤
          ‖pinCfg p a b z t - pinCfg p a b z y‖ + ‖pinCfg p a b z y - pinCfg p a b z x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (pinCfg p a b z t - pinCfg p a b z y)
            (pinCfg p a b z y - pinCfg p a b z x)
      have hlen : ((SimpleGraph.Walk.cons hxy w).length : ℝ) = (w.length : ℝ) + 1 := by
        simp [SimpleGraph.Walk.length_cons]
      rw [hlen]
      linarith [hRmax_ge y x]
  let walkTo : ∀ v : V, H.Walk a v := fun v ↦ Classical.choice (hconn a v)
  let C : ℝ := ‖p a‖ + ∑ v : V, ((walkTo v).length : ℝ) * Rmax
  have hC_nonneg : 0 ≤ C := add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) hRmax_nonneg)
  have hbdd : Bornology.IsBounded M := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : PinCoord a b → ℝ)]
    refine ⟨C, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC_nonneg]
    intro j
    rcases j with ⟨⟨v, hva, hvb⟩, k⟩
    have hcoord : ‖z (⟨v, hva, hvb⟩, k)‖ ≤ ‖pinCfg p a b z v‖ := by
      rw [← pinCfg_of_ne p a b z hva hvb k]
      exact PiLp.norm_apply_le (pinCfg p a b z v) k
    have hv_norm : ‖pinCfg p a b z v‖ ≤ ‖p a‖ + ((walkTo v).length : ℝ) * Rmax := by
      have htri : ‖pinCfg p a b z v‖ ≤ ‖pinCfg p a b z v - p a‖ + ‖p a‖ := by
        simpa [sub_add_cancel] using norm_add_le (pinCfg p a b z v - p a) (p a)
      have hwb := hwalk_bound hz (walkTo v)
      rw [pinCfg_a] at hwb
      linarith
    have hsum_le : ((walkTo v).length : ℝ) * Rmax ≤ ∑ u : V, ((walkTo u).length : ℝ) * Rmax :=
      Finset.single_le_sum (f := fun u ↦ ((walkTo u).length : ℝ) * Rmax)
        (fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) hRmax_nonneg) (Finset.mem_univ v)
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Local flow-box coverage for the pinned fiber `M_H` at any regular point `w ∈ M_H`. -/
private lemma flowbox_of_fiber {H : SimpleGraph V} (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hab : a ≠ b) {B : Finset (Sym2 V)}
    (hBsub : (B : Set (Sym2 V)) ⊆ H.edgeSet) (κ : PinCoord a b ≃ Option B)
    (X : (PinCoord a b → ℝ) → (PinCoord a b → ℝ))
    (hX_def : X = fun z ↦ crossVec κ (jacMat p a b (fun e : B ↦ planarEdgePoly e.val) z))
    (hX_smooth : ContDiff ℝ (⊤ : ℕ∞) X)
    (M : Set (PinCoord a b → ℝ))
    (hM_def : M = {z | ∀ e ∈ H.edgeSet,
      MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e) =
        MvPolynomial.aeval (flatConfig p) (planarEdgePoly e)})
    (hinv : ∀ z ∈ M, ∀ (φ : ℝ → PinCoord a b → ℝ) (ε : ℝ), 0 < ε → φ 0 = z →
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (X (φ t)) t) → ∀ t ∈ Set.Ioo (-ε) ε, φ t ∈ M)
    {w : PinCoord a b → ℝ} (hwM : w ∈ M) (hXw : X w ≠ 0) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ φ : ℝ → PinCoord a b → ℝ,
      φ 0 = w ∧ (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (X (φ t)) t ∧ φ t ∈ M) ∧
      ∀ z ∈ M ∩ Metric.ball w r, ∃ t ∈ Set.Ioo (-ε) ε, φ t = z := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : PinCoord a b, X w j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hXw (funext hall)
  -- Define the chart `Φ(z) = ((f_e(z))_{e ∈ B}, z j₀)` whose derivative at `w` is invertible.
  let Φ : (PinCoord a b → ℝ) → (B → ℝ) × ℝ := fun z ↦
    (fun e : B ↦ MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e.val), z j₀)
  let L₁ : (PinCoord a b → ℝ) →L[ℝ] (B → ℝ) :=
    ContinuousLinearMap.pi fun e : B ↦
      ∑ j : PinCoord a b,
        (MvPolynomial.aeval (flatPin p a b w) (MvPolynomial.pderiv (j.1.val, j.2)
          (planarEdgePoly e.val)) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ) j
  let L₂ : (PinCoord a b → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ) j₀
  let L : (PinCoord a b → ℝ) →L[ℝ] (B → ℝ) × ℝ := L₁.prod L₂
  have hΦ_deriv : HasStrictFDerivAt Φ L w :=
    (hasStrictFDerivAt_pi.mpr fun e : B ↦
      hasStrictFDerivAt_aeval_flatPin p hab (planarEdgePoly e.val) w).prodMk
      L₂.hasStrictFDerivAt
  have hL_inj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro h hh
    have hker_mat : augMat κ (jacMat p a b (fun e : B ↦ planarEdgePoly e.val) w)
        (Pi.single j₀ (1 : ℝ)) *ᵥ (fun c ↦ h (κ.symm c)) = 0 := by
      ext r
      change ∑ c : Option B, augMat κ (jacMat p a b (fun e : B ↦ planarEdgePoly e.val) w)
        (Pi.single j₀ (1 : ℝ)) r c * h (κ.symm c) = 0
      rw [← Fintype.sum_equiv κ
        (fun j ↦ augMat κ (jacMat p a b (fun e : B ↦ planarEdgePoly e.val) w)
          (Pi.single j₀ (1 : ℝ)) r (κ j) * h j) _ (fun j ↦ by simp)]
      cases r with
      | some e =>
        have he := congr_fun (congrArg Prod.fst hh) e
        simpa [L, L₁, augMat_some, jacMat_apply] using he
      | none =>
        have hj := congrArg Prod.snd hh
        simp only [augMat_none, Equiv.symm_apply_apply, Pi.single_apply]
        rw [Finset.sum_eq_single j₀]
        · simpa [L, L₂] using hj
        · intro j _ hne; simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hdet : (augMat κ (jacMat p a b (fun e : B ↦ planarEdgePoly e.val) w)
        (Pi.single j₀ (1 : ℝ))).det ≠ 0 := by
      simpa [hX_def, crossVec_apply] using hj₀
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hker_mat
    ext j
    have := congr_fun hzero (κ j)
    simpa using this
  have hfin_eq : Module.finrank ℝ (PinCoord a b → ℝ) = Module.finrank ℝ ((B → ℝ) × ℝ) := by
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      Fintype.card_congr κ, Fintype.card_option]
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hL_inj⟩
  let eL : (PinCoord a b → ℝ) ≃L[ℝ] (B → ℝ) × ℝ :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have hΦ_deriv' : HasStrictFDerivAt Φ (eL : (PinCoord a b → ℝ) →L[ℝ] (B → ℝ) × ℝ) w := by
    convert hΦ_deriv using 1
    ext v <;> rfl
  have hev_linv := hΦ_deriv'.eventually_left_inverse
  rw [Metric.eventually_nhds_iff] at hev_linv
  obtain ⟨r₀, hr₀_pos, hr₀_inv⟩ := hev_linv
  -- Take a local integral curve `φ` of `X` from `w`
  obtain ⟨φ, hφ0, ε₀, hε₀_pos, hφd⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (hX_smooth.contDiffAt.of_le (by simp)) (x₀ := w) 0
  simp only [zero_sub, zero_add] at hφd
  have hφM : ∀ t ∈ Set.Ioo (-ε₀) ε₀, φ t ∈ M := hinv w hwM φ ε₀ hε₀_pos hφ0 hφd
  have hφ_cont0 : ContinuousAt φ 0 :=
    (hφd 0 ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩).continuousAt
  have hev_in_ball : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ Metric.ball w r₀ :=
    hφ_cont0.eventually (by rw [hφ0]; exact Metric.ball_mem_nhds w hr₀_pos)
  rw [Metric.eventually_nhds_iff] at hev_in_ball
  obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := hev_in_ball
  let η := min ε₀ η₀
  have hη_pos : 0 < η := lt_min hε₀_pos hη₀_pos
  have hj₀_deriv : HasDerivAt (fun t ↦ φ t j₀ - w j₀) (X w j₀) 0 := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PinCoord a b ↦ ℝ) j₀).hasFDerivAt
      |>.comp_hasDerivAt 0 (hφd 0 ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩)
    simpa [hφ0] using h1.sub_const (w j₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hsigns⟩ :=
    exists_opposite_signs_of_hasDerivAt_ne_zero (by simp [hφ0]) hj₀_deriv hj₀ hη_pos
  let r := min r₀ (min |φ δ₁ j₀ - w j₀| |φ (-δ₁) j₀ - w j₀|)
  have hr_pos : 0 < r := by
    refine lt_min hr₀_pos (lt_min ?_ ?_)
    · rcases hsigns with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact abs_pos.mpr (ne_of_gt h1)
      · exact abs_pos.mpr (ne_of_lt h1)
    · rcases hsigns with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact abs_pos.mpr (ne_of_lt h2)
      · exact abs_pos.mpr (ne_of_gt h2)
  refine ⟨r, hr_pos, ε₀, hε₀_pos, φ, hφ0, fun t ht ↦ ⟨hφd t ht, hφM t ht⟩, fun z ⟨hzM, hzb⟩ ↦ ?_⟩
  have hcont_j₀ : ContinuousOn (fun t ↦ φ t j₀) (Set.Icc (-δ₁) δ₁) := fun t ht ↦ by
    have htIoo : t ∈ Set.Ioo (-ε₀) ε₀ :=
      ⟨by linarith [ht.1, min_le_left ε₀ η₀], by linarith [ht.2, min_le_left ε₀ η₀]⟩
    exact ((continuous_apply j₀).continuousAt.comp (hφd t htIoo).continuousAt).continuousWithinAt
  have hzj₀_dist : |z j₀ - w j₀| < min |φ δ₁ j₀ - w j₀| |φ (-δ₁) j₀ - w j₀| := by
    have h1 : |z j₀ - w j₀| ≤ dist z w := by
      rw [dist_eq_norm]
      exact norm_le_pi_norm (z - w) j₀
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Metric.mem_ball.mp hzb) (min_le_right _ _))
  have hex_t : ∃ t ∈ Set.Icc (-δ₁) δ₁, φ t j₀ = z j₀ := by
    rcases hsigns with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · have hlo : φ (-δ₁) j₀ ≤ z j₀ := by
        have := lt_of_lt_of_le hzj₀_dist (min_le_right _ _)
        rw [abs_of_neg hn, abs_lt] at this; linarith
      have hhi : z j₀ ≤ φ δ₁ j₀ := by
        have := lt_of_lt_of_le hzj₀_dist (min_le_left _ _)
        rw [abs_of_pos hp, abs_lt] at this; linarith
      exact intermediate_value_Icc (by linarith) hcont_j₀ ⟨hlo, hhi⟩
    · have hlo : φ δ₁ j₀ ≤ z j₀ := by
        have := lt_of_lt_of_le hzj₀_dist (min_le_left _ _)
        rw [abs_of_neg hn, abs_lt] at this; linarith
      have hhi : z j₀ ≤ φ (-δ₁) j₀ := by
        have := lt_of_lt_of_le hzj₀_dist (min_le_right _ _)
        rw [abs_of_pos hp, abs_lt] at this; linarith
      exact intermediate_value_Icc' (by linarith) hcont_j₀ ⟨hlo, hhi⟩
  obtain ⟨t, htIcc, hφtj₀⟩ := hex_t
  have htIoo : t ∈ Set.Ioo (-ε₀) ε₀ :=
    ⟨by linarith [htIcc.1, min_le_left ε₀ η₀], by linarith [htIcc.2, min_le_left ε₀ η₀]⟩
  have hφt_ball : dist (φ t) w < r₀ := by
    have ht_η₀ : dist t 0 < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [htIcc.1, min_le_right ε₀ η₀], by linarith [htIcc.2, min_le_right ε₀ η₀]⟩
    exact Metric.mem_ball.mp (hη₀_ball ht_η₀)
  have hz_ball : dist z w < r₀ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hzb) (min_le_left _ _)
  have hΦ_eq : Φ (φ t) = Φ z := by
    apply Prod.ext
    · ext e
      have h1 := (by rw [hM_def] at hφM; exact hφM t htIoo e.val (hBsub e.property))
      have h2 := (by rw [hM_def] at hzM; exact hzM e.val (hBsub e.property))
      exact h1.trans h2.symm
    · exact hφtj₀
  refine ⟨t, htIoo, ?_⟩
  calc φ t = hΦ_deriv'.localInverse Φ eL w (Φ (φ t)) := (hr₀_inv hφt_ball).symm
    _ = hΦ_deriv'.localInverse Φ eL w (Φ z) := by rw [hΦ_eq]
    _ = z := hr₀_inv hz_ball

omit [DecidableEq V] in
/-- **Hendrickson's Redundant Rigidity Theorem (Planar)**: a globally rigid generic framework in
`ℝ²` on at least `4` vertices has a redundantly `2`-rigid underlying graph. -/
theorem isRedundantlyRigidGraph_of_isGloballyRigid_planar
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) (hglob : IsGloballyRigid G p) :
    G.IsRedundantlyRigidGraph 2 := by
  classical
  have hrig : IsInfinitesimallyRigid G p :=
    isInfinitesimallyRigid_of_isGloballyRigid_planar hV hp hglob
  have hch : (2 + 1).choose 2 = 3 := by decide
  have hGrk : G.rigidityRank 2 + 3 = 2 * Fintype.card V := by
    have h := (isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig G (by omega) hp).mp hrig
    rwa [hch] at h
  rw [isRedundantlyRigidGraph_two_iff]
  refine ⟨by omega, hGrk, fun eStar heStar ↦ ?_⟩
  by_contra hnot
  let H : SimpleGraph V := G.deleteEdges {eStar}
  have hHle : H ≤ G := G.deleteEdges_le {eStar}
  have hHrk_le : H.rigidityRank 2 ≤ G.rigidityRank 2 := rigidityRank_mono hHle 2
  have hHrk_ge : G.rigidityRank 2 ≤ H.rigidityRank 2 + 1 := by
    have hdel : H.rigidityRank 2 = (G.rigidityMatroid 2).rk H.edgeSet := by
      rw [rigidityRank_def, ← rigidityMatroid_restrict_of_le hHle 2,
        ← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
    have hsub : G.edgeSet ⊆ insert eStar H.edgeSet := by
      rw [edgeSet_deleteEdges, Set.insert_sdiff_self_of_mem heStar]
    have h1 := (G.rigidityMatroid 2).rk_mono hsub
    have h2 := (G.rigidityMatroid 2).rk_insert_le
      ((G.rigidityMatroid 2).isRkFinite_set H.edgeSet) eStar
    rw [← G.rigidityMatroid_ground 2, Matroid.rk_ground, ← rigidityRank_def] at h1
    omega
  have hHrk : H.rigidityRank 2 = 2 * Fintype.card V - 4 := by
    change ¬ H.rigidityRank 2 + 3 = 2 * Fintype.card V at hnot
    omega
  -- `G` is 3-vertex-connected, so `H = G - eStar` is connected and has an edge `s(a, b)`.
  have h3 : G.IsVertexConnected 3 :=
    hglob.isVertexConnected (d := 2) (by decide) hV hp.inGeneralPosition
  have hHconn : H.Connected :=
    connected_deleteEdges_singleton_of_isVertexConnected_three hV h3 eStar
  obtain ⟨a, b, habH⟩ : ∃ a b : V, H.Adj a b := by
    obtain ⟨a⟩ := hHconn.nonempty
    obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
    obtain ⟨w⟩ := hHconn a b
    cases w with
    | nil => exact (hba rfl).elim
    | @cons _ c _ hac _ => exact ⟨a, c, hac⟩
  have hab : a ≠ b := habH.ne
  have hpab : p a ≠ p b := hp.injective (by decide) |>.ne hab
  obtain ⟨B, habB, hB₀, hBcard⟩ := exists_isBase_insert_edge habH
  have hBcard_eq : B.card = 2 * Fintype.card V - 5 := by omega
  have hBsub : (B : Set (Sym2 V)) ⊆ H.edgeSet :=
    (Set.subset_insert _ _).trans (by simpa [H.rigidityMatroid_ground 2] using hB₀.subset_ground)
  have heStar_not_H : eStar ∉ H.edgeSet := by simp [H]
  have heStar_not_B₀ : eStar ∉ insert s(a, b) (B : Set (Sym2 V)) := fun hmem ↦
    heStar_not_H (by simpa [H.rigidityMatroid_ground 2] using hB₀.subset_ground hmem)
  -- `insert eStar (insert s(a, b) B)` is independent in `G.rigidityMatroid 2`
  have hli_eStar : LinearIndepOn ℝ (undirectedRigidityRow p)
      (insert s(a, b) (insert eStar (B : Set (Sym2 V)))) := by
    have hB₀_indG : (G.rigidityMatroid 2).Indep (insert s(a, b) (B : Set (Sym2 V))) := by
      have h := hB₀.indep
      rw [← rigidityMatroid_restrict_of_le hHle 2, Matroid.restrict_indep_iff] at h
      exact h.1
    have hnot_cl : eStar ∉ (G.rigidityMatroid 2).closure (insert s(a, b) (B : Set (Sym2 V))) := by
      intro hcl
      have hcl_H : (G.rigidityMatroid 2).closure (insert s(a, b) (B : Set (Sym2 V))) =
          (G.rigidityMatroid 2).closure H.edgeSet := by
        have h1 : (G.rigidityMatroid 2).IsBasis (insert s(a, b) (B : Set (Sym2 V))) H.edgeSet := by
          have hb := hB₀
          rw [← rigidityMatroid_restrict_of_le hHle 2, Matroid.isBase_restrict_iff
            (by rw [G.rigidityMatroid_ground 2]; exact edgeSet_mono hHle)] at hb
          exact hb
        exact h1.closure_eq_closure
      rw [hcl_H] at hcl
      have hrk_eq : (G.rigidityMatroid 2).rk G.edgeSet = (G.rigidityMatroid 2).rk H.edgeSet := by
        have hsub : G.edgeSet ⊆ (G.rigidityMatroid 2).closure H.edgeSet := by
          intro e he
          by_cases h : e = eStar
          · exact h ▸ hcl
          · exact (G.rigidityMatroid 2).subset_closure H.edgeSet
              (by rw [G.rigidityMatroid_ground 2]; exact G.edgeSet_deleteEdges {eStar} ▸
                Set.sdiff_subset)
              (by rw [edgeSet_deleteEdges]; exact ⟨he, by simpa using h⟩)
        have h1 := (G.rigidityMatroid 2).rk_mono hsub
        rw [Matroid.rk_closure_eq] at h1
        have h2 := (G.rigidityMatroid 2).rk_mono (show H.edgeSet ⊆ G.edgeSet from
          SimpleGraph.edgeSet_mono hHle)
        omega
      have hdel : H.rigidityRank 2 = (G.rigidityMatroid 2).rk H.edgeSet := by
        rw [rigidityRank_def, ← rigidityMatroid_restrict_of_le hHle 2,
          ← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
      rw [← G.rigidityMatroid_ground 2, Matroid.rk_ground, ← rigidityRank_def, ← hdel] at hrk_eq
      omega
    have hind_ins : (G.rigidityMatroid 2).Indep
        (insert eStar (insert s(a, b) (B : Set (Sym2 V)))) :=
      hB₀_indG.insert_indep_iff.mpr (Or.inl ⟨heStar, hnot_cl⟩)
    have hli := ((rigidityMatroid_indep_iff_of_isGenericConfig G hp).mp hind_ins).2
    rwa [Set.insert_comm] at hli
  -- Build equivalence `κ : PinCoord a b ≃ Option B` and cross-product vector field `X`.
  have hcard_eq : Fintype.card (PinCoord a b) = Fintype.card (Option B) := by
    have hcc := card_pinCoord hab
    simp only [Fintype.card_option, Fintype.card_coe]
    omega
  let κ : PinCoord a b ≃ Option B := Fintype.equivOfCardEq hcard_eq
  let Q : B → MvPolynomial (V × Fin 2) ℚ := fun e ↦ planarEdgePoly e.val
  let X : (PinCoord a b → ℝ) → (PinCoord a b → ℝ) := fun z ↦ crossVec κ (jacMat p a b Q z)
  have hX_smooth : ContDiff ℝ (⊤ : ℕ∞) X := contDiff_crossVec_jacMat p a b κ Q
  let M : Set (PinCoord a b → ℝ) := {z | ∀ e ∈ H.edgeSet,
    MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e) =
      MvPolynomial.aeval (flatConfig p) (planarEdgePoly e)}
  let z₀ : PinCoord a b → ℝ := unpinCfg p a b
  have hz₀M : z₀ ∈ M := fun e _ ↦ by simp [z₀]
  have hM_compact : IsCompact M := isCompact_fiber_of_connected hHconn p
  -- Every `z ∈ M` is a regular point of `jacMat Q z`.
  have hli_at_p_full := pinning_jacobian_linearIndependent p hpab (B : Set (Sym2 V)) habB
    ((rigidityMatroid_indep_iff_of_isGenericConfig H hp).mp hB₀.indep).2
  have hM_reg : ∀ z ∈ M, LinearIndependent ℝ (jacMat p a b Q z).row := fun z hz ↦ by
    rw [linearIndependent_jacMat_iff_pinned p hab]
    have hFp : ∀ i : (Bool × Fin 2) ⊕ B,
        MvPolynomial.aeval (flatPin p a b z) (pinnedFamily a b Q i) =
          MvPolynomial.aeval (flatConfig p) (pinnedFamily a b Q i) := fun i ↦ by
      rcases i with ⟨flag, k⟩ | e
      · cases flag
        · simp [pinnedFamily_inl, flatPin_def, flatConfig_apply, pinCfg_a]
        · simp [pinnedFamily_inl, flatPin_def, flatConfig_apply, pinCfg_b p hab]
      · exact hz e.val (hBsub e.property)
    exact generic_jacobian_linearIndependent_rows (pinnedFamily a b Q)
      ((flatConfig_isGenericConfig_iff p).mp hp) hli_at_p_full hFp
  have hX_ne : ∀ z ∈ M, X z ≠ 0 := fun z hz ↦
    crossVec_ne_zero_of_linearIndependent κ (hM_reg z hz)
  have hno_fix : ∀ z ∈ M, reflectPin p a b z ≠ z := fun z hz ↦
    reflectPin_ne_self_of_linearIndependent p hV hab hpab (fun e : B ↦ e.val)
      (by simpa [Fintype.card_coe] using hBcard_eq) (hM_reg z hz)
  -- Tangency of `X` to every edge of `H` identically on `PinCoord a b → ℝ`.
  have horth_H : ∀ e ∈ H.edgeSet, ∀ z : PinCoord a b → ℝ,
      X z ⬝ᵥ gradPin p a b (planarEdgePoly e) z = 0 := fun e he z ↦
    crossVec_dotProduct_gradPin_eq_zero hp hab κ Q (planarEdgePoly e)
      (gradFull_mem_span_pinned_of_isBase hp hab habB hB₀ he) z
  have hinv : ∀ z ∈ M, ∀ (φ : ℝ → PinCoord a b → ℝ) (ε : ℝ), 0 < ε → φ 0 = z →
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt φ (X (φ t)) t) → ∀ t ∈ Set.Ioo (-ε) ε, φ t ∈ M := by
    intro z hz φ ε hε hφ0 hφd t ht e heH
    let ψ : ℝ → ℝ := fun s ↦ MvPolynomial.aeval (flatPin p a b (φ s)) (planarEdgePoly e)
    have hψd : ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt ψ 0 s := fun s hs ↦ by
      have hd := hasDerivAt_aeval_flatPin_comp p hab (planarEdgePoly e) (hφd s hs)
      rwa [horth_H e heH (φ s)] at hd
    have hconst : ψ t = ψ 0 :=
      (convex_Ioo (-ε) ε).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hψd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs)
            (hψd s hs).differentiableAt, (hψd s hs).hasFDerivAt.fderiv]
          simp) ht ⟨neg_lt_zero.mpr hε, hε⟩
    rw [show MvPolynomial.aeval (flatPin p a b (φ t)) (planarEdgePoly e) = ψ t from rfl,
      hconst, show ψ 0 = MvPolynomial.aeval (flatPin p a b z) (planarEdgePoly e) by simp [ψ, hφ0]]
    exact hz e heH
  -- Apply compact periodic flow theorem!
  obtain ⟨γ, T₀, K, hXLip, hT₀_pos, hγ0, hγM, hγd, hγ_per, hγ_inj⟩ :=
    exists_periodic_orbit_on_compact hX_smooth hM_compact hz₀M hX_ne hinv
      (fun w hw ↦ flowbox_of_fiber p hab hBsub κ X rfl hX_smooth M rfl hinv hw (hX_ne w hw))
  -- Define `g(t) = f_{eStar}(γ t) - f_{eStar}(z₀)` and show `g'(0) ≠ 0`.
  let g : ℝ → ℝ := fun t ↦
    MvPolynomial.aeval (flatPin p a b (γ t)) (planarEdgePoly eStar) -
      MvPolynomial.aeval (flatConfig p) (planarEdgePoly eStar)
  have hg0 : g 0 = 0 := by simp [g, hγ0, z₀]
  have hgd : ∀ t : ℝ, HasDerivAt g (X (γ t) ⬝ᵥ gradPin p a b (planarEdgePoly eStar) (γ t)) t :=
    fun t ↦ (hasDerivAt_aeval_flatPin_comp p hab (planarEdgePoly eStar) (hγd t)).sub_const _
  have hgd0_ne : X (γ 0) ⬝ᵥ gradPin p a b (planarEdgePoly eStar) (γ 0) ≠ 0 := by
    rw [hγ0]
    dsimp only [X]
    rw [crossVec_dotProduct, ← det_pinnedAug_eq_augMat p hab κ Q (planarEdgePoly eStar) z₀]
    apply det_ne_zero_of_linearIndependent_rows
    have hli_aug := pinning_jacobian_linearIndependent p hpab
      (insert eStar (B : Set (Sym2 V)))
      (by intro h; rcases Set.mem_insert_iff.mp h with h1 | h2
          · exact heStar_not_B₀ (h1 ▸ Set.mem_insert _ _)
          · exact habB h2) hli_eStar
    -- Reindex rows via `eSum` and columns via `eCol`.
    let eRow : Option B ≃ ↥(insert eStar (B : Set (Sym2 V))) :=
      { toFun := Option.elim' ⟨eStar, Set.mem_insert _ _⟩
          (fun e ↦ ⟨e.val, Set.mem_insert_of_mem _ e.property⟩)
        invFun := fun e ↦
          if h : e.val = eStar then none
          else some ⟨e.val, (Set.mem_insert_iff.mp e.property).resolve_left h⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some e =>
            have hne : e.val ≠ eStar :=
                fun h ↦ heStar_not_B₀ (Set.mem_insert_of_mem _ (h ▸ e.property))
            simp [hne]
        right_inv := fun e ↦ by
          by_cases h : e.val = eStar
          · simp [h, Subtype.ext_iff]
          · simp [h] }
    let eSum : (Bool × Fin 2) ⊕ Option B ≃ (Bool × Fin 2) ⊕ ↥(insert eStar (B : Set (Sym2 V))) :=
      Equiv.sumCongr (Equiv.refl _) eRow
    let eCol : (Bool × Fin 2) ⊕ Option B ≃ V × Fin 2 :=
      (Equiv.sumCongr (Equiv.refl _) κ.symm).trans (pinCoordEquiv hab)
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hc' : ∑ i : (Bool × Fin 2) ⊕ ↥(insert eStar (B : Set (Sym2 V))),
        c (eSum.symm i) •
          (Matrix.of fun (i : (Bool × Fin 2) ⊕ ↥(insert eStar (B : Set (Sym2 V))))
              (j : V × Fin 2) ↦
            (MvPolynomial.aeval (flatConfig p)
              (MvPolynomial.pderiv j (Sum.elim (fun bk : Bool × Fin 2 ↦
                MvPolynomial.X (if bk.1 then b else a, bk.2))
                (fun e : ↥(insert eStar (B : Set (Sym2 V))) ↦ planarEdgePoly e.val) i)) : ℝ)).row i
        = 0 := by
      ext x
      have hx := congr_fun hc (eCol.symm x)
      rw [← eSum.sum_comp]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Equiv.symm_apply_apply, Matrix.row_apply, Matrix.of_apply] at hx ⊢
      rw [← hx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [eCol.apply_symm_apply, show flatPin p a b z₀ = flatConfig p from flatPin_unpinCfg p a b]
      rcases i with bk | o
      · simp [eSum]
      · cases o <;> simp [eSum, eRow, Q]
    have h0 := Fintype.linearIndependent_iff.mp hli_aug (fun i ↦ c (eSum.symm i)) hc' (eSum r)
    simpa using h0
  -- Any `t*` with `g t* = 0` gives a `G`-equivalent configuration, so `γ t* ∈ {z₀, reflectPin z₀}`.
  have hzero_imp_pair : ∀ t : ℝ, g t = 0 → γ t = z₀ ∨ γ t = reflectPin p a b z₀ := fun t hgt ↦ by
    have hequiv : AreFrameworkEquivalent G p (pinCfg p a b (γ t)) := by
      rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
      intro u v huv
      by_cases heq : s(u, v) = eStar
      · have h1 : MvPolynomial.aeval (flatPin p a b (γ t)) (planarEdgePoly s(u, v)) =
            MvPolynomial.aeval (flatConfig p) (planarEdgePoly s(u, v)) := by
          rw [heq]; linarith [hgt]
        simpa [flatPin_def, aeval_planarEdgePoly] using h1.symm
      · have hmemH : s(u, v) ∈ H.edgeSet := by
          rw [edgeSet_deleteEdges]; exact ⟨G.mem_edgeSet.mpr huv, by simpa using heq⟩
        have h1 := hγM t s(u, v) hmemH
        simpa [flatPin_def, aeval_planarEdgePoly] using h1.symm
    exact eq_or_eq_reflectPin_of_areFrameworkCongruent hp.inGeneralPosition (by omega) hab
      (hglob _ hequiv)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hgd t).continuousAt
  -- Split on whether `reflectPin p a b z₀` lies on the periodic orbit `γ([0, T₀))`.
  by_cases hhit : ∃ s ∈ Set.Ico 0 T₀, γ s = reflectPin p a b z₀
  · obtain ⟨s, hsIco, hγs⟩ := hhit
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hsIco.1
      rw [hs0, hγ0] at hγs
      exact reflectPin_unpinCfg_ne hp.inGeneralPosition (by omega) hab hγs.symm
    obtain ⟨σ, hσ, hX_ref⟩ := exists_sign_crossVec_reflectPin p hab hpab κ (fun e : B ↦ e.val)
    -- Reflected curve `η(t) = reflectPin (γ (σ * t))` solves `η' = X(η)` in `M` with `η 0 = γ s`.
    let η : ℝ → PinCoord a b → ℝ := fun t ↦ reflectPin p a b (γ (σ * t))
    have hη_sol : ∀ t : ℝ, HasDerivAt η (X (η t)) t ∧ η t ∈ M := fun t ↦ by
      have hmul : HasDerivAt (fun u : ℝ ↦ σ * u) σ t := by
        simpa using (hasDerivAt_id t).const_mul σ
      have hγ_comp : HasDerivAt (fun u ↦ γ (σ * u)) (σ • X (γ (σ * t))) t :=
        (hγd (σ * t)).scomp t hmul
      have href_d : HasDerivAt η (reflectMat p a b *ᵥ (σ • X (γ (σ * t)))) t :=
        hasDerivAt_reflectPin_comp p a b hγ_comp
      have hX_eq : reflectMat p a b *ᵥ (σ • X (γ (σ * t))) = X (η t) := by
        rw [Matrix.mulVec_smul]
        exact (hX_ref (γ (σ * t))).symm
      rw [hX_eq] at href_d
      refine ⟨href_d, fun e heH ↦ ?_⟩
      rw [aeval_planarEdgePoly_reflectPin p hpab]
      exact hγM (σ * t) e heH
    have hη_eq : η = fun t ↦ γ (s + t) :=
      ODE_solution_unique_univ (v := fun _ ↦ X) (s := fun _ ↦ M) (t₀ := 0)
        (fun _ ↦ hXLip) hη_sol
        (fun t ↦ ⟨by
          simpa [Function.comp_def] using (hγd (s + t)).scomp t ((hasDerivAt_id t).const_add s),
          hγM _⟩)
        (by simp [η, hγ0, hγs])
    rcases hσ with rfl | rfl
    · -- `σ = 1`: `reflectPin (γ t) = γ (s + t)`, so `g (s + t) = g t`!
      have hg_shift : ∀ t : ℝ, g (s + t) = g t := fun t ↦ by
        have ht := congr_fun hη_eq t
        dsimp only [η] at ht
        rw [one_mul] at ht
        dsimp only [g]
        rw [← ht, aeval_planarEdgePoly_reflectPin p hpab]
      obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hsigns⟩ :=
        exists_opposite_signs_of_hasDerivAt_ne_zero hg0 (hgd 0) hgd0_ne (half_pos hs_pos)
      have hgs_sub : g (s - δ₁) = g (-δ₁) := by
        have := hg_shift (-δ₁); rwa [← sub_eq_add_neg] at this
      have hex_zero : ∃ tStar ∈ Set.Icc δ₁ (s - δ₁), g tStar = 0 := by
        rcases hsigns with ⟨hp, hn⟩ | ⟨hn, hp⟩
        · exact intermediate_value_Icc' (by linarith) hg_cont.continuousOn
            ⟨by linarith, by linarith⟩
        · exact intermediate_value_Icc (by linarith) hg_cont.continuousOn
            ⟨by linarith, by linarith⟩
      obtain ⟨tStar, htStar_Icc, hgtStar⟩ := hex_zero
      have htStar_Ico : tStar ∈ Set.Ico 0 T₀ :=
        ⟨by linarith [htStar_Icc.1], by linarith [htStar_Icc.2, hsIco.2]⟩
      rcases hzero_imp_pair tStar hgtStar with h1 | h2
      · have heq := hγ_inj htStar_Ico ⟨le_rfl, hT₀_pos⟩ (h1.trans hγ0.symm)
        linarith [htStar_Icc.1]
      · have heq := hγ_inj htStar_Ico hsIco (h2.trans hγs.symm)
        linarith [htStar_Icc.2]
    · -- `σ = -1`: `reflectPin (γ (-t)) = γ (s + t)` gives fixed point at `t = -s / 2`!
      have hpt := congr_fun hη_eq (-(s / 2))
      dsimp only [η] at hpt
      have harg1 : (-1 : ℝ) * -(s / 2) = s / 2 := by ring
      have harg2 : s + -(s / 2) = s / 2 := by ring
      rw [harg1, harg2] at hpt
      exact hno_fix (γ (s / 2)) (hγM (s / 2)) hpt
  · -- `reflectPin p a b z₀` does NOT lie on `γ([0, T₀))`: find a root `tStar ∈ (0, T₀)`.
    push Not at hhit
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hsigns⟩ :=
      exists_opposite_signs_of_hasDerivAt_ne_zero hg0 (hgd 0) hgd0_ne (half_pos hT₀_pos)
    have hg_per : g (T₀ - δ₁) = g (-δ₁) := by
      have h1 : γ (-δ₁ + T₀) = γ (-δ₁) := hγ_per (-δ₁)
      have h2 : T₀ - δ₁ = -δ₁ + T₀ := by ring
      dsimp only [g]; rw [h2, h1]
    have hex_zero : ∃ tStar ∈ Set.Icc δ₁ (T₀ - δ₁), g tStar = 0 := by
      rcases hsigns with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · exact intermediate_value_Icc' (by linarith) hg_cont.continuousOn
          ⟨by linarith, by linarith⟩
      · exact intermediate_value_Icc (by linarith) hg_cont.continuousOn
          ⟨by linarith, by linarith⟩
    obtain ⟨tStar, htStar_Icc, hgtStar⟩ := hex_zero
    have htStar_Ico : tStar ∈ Set.Ico 0 T₀ :=
      ⟨by linarith [htStar_Icc.1], by linarith [htStar_Icc.2]⟩
    rcases hzero_imp_pair tStar hgtStar with h1 | h2
    · have heq := hγ_inj htStar_Ico ⟨le_rfl, hT₀_pos⟩ (h1.trans hγ0.symm)
      linarith [htStar_Icc.1]
    · exact hhit tStar htStar_Ico h2

end HendricksonRedundant

end EuclideanGeometry

