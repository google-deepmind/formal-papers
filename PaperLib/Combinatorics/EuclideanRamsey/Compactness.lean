module

public import PaperLib.Combinatorics.EuclideanRamsey.Basic

import Mathlib.Combinatorics.Compactness

/-!
# Euclidean Ramsey Compactness and the Product Theorem

De Bruijn--Erdős compactness for finite Ramsey witnesses (`Set.EuclideanArrow.exists_finite_subset`)
and the Erdős--Graham--Montgomery--Rothschild--Spencer--Straus (1973) Product Theorem for binary
and finite indexed `L²` Cartesian products (`Set.IsEuclideanRamsey.euclidProd`,
`Set.IsEuclideanRamsey.euclidPi`).

## Main declarations

- `Set.EuclideanArrow.exists_finite_subset`: if `T` is finite and `S` arrows `T` in `r` colors,
  then some finite subset `A ⊆ S` already arrows `T` in `r` colors.
- `Set.IsEuclideanRamsey.euclidProd`: if `A ⊆ E` and `B ⊆ F` are Ramsey configurations, then
  `A.euclidProd B ⊆ WithLp 2 (E × F)` is Ramsey.
- `Set.IsEuclideanRamsey.euclidPi`: any finite `L²` Cartesian product `Set.euclidPi S` of Ramsey
  configurations is Ramsey.

## References

* Kenneth Moore, *A pyramid with a Ramsey base is Ramsey*, arXiv:2608.09649 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### 1. Finite Witness Compactness (de Bruijn--Erdős / Rado Selection) -/

/-- **Finite witness compactness**: if `T` is finite and `S.EuclideanArrow r T`, then there exists
a finite subset `A ⊆ S` satisfying `A.EuclideanArrow r T`. -/
theorem EuclideanArrow.exists_finite_subset {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : Set E} {r : ℕ} {T : Set F} (hT : T.Finite) (h : S.EuclideanArrow r T) :
    ∃ A : Set E, A ⊆ S ∧ A.Finite ∧ A.EuclideanArrow r T := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨x₀, hx₀⟩ := euclideanArrow_zero_colors_iff.mp h
    exact ⟨{x₀}, Set.singleton_subset_iff.mpr hx₀, Set.finite_singleton x₀,
      euclideanArrow_zero_colors_iff.mpr ⟨x₀, rfl⟩⟩
  · by_contra hno
    push Not at hno
    have hbad : ∀ s : Finset S, ∃ χs : s → Fin r,
        ∀ (c : Fin r) (T' : Set E) (hsub : T' ⊆ (s.image Subtype.val : Set E)),
          T.AreCongruent T' → ¬ ∀ x (hx : x ∈ T'),
            χs ⟨⟨x, (by
              rcases Finset.mem_coe.mp (hsub hx) with hmem
              rcases Finset.mem_image.mp hmem with ⟨y, _, rfl⟩
              exact y.property)⟩, (by
              rcases Finset.mem_coe.mp (hsub hx) with hmem
              rcases Finset.mem_image.mp hmem with ⟨⟨y, hy⟩, hy_mem, rfl⟩
              exact hy_mem)⟩ = c := by
      intro s
      let A : Set E := (s.image Subtype.val : Set E)
      have hA_sub : A ⊆ S := by
        rintro _ hmem
        rcases Finset.mem_coe.mp hmem with hmem'
        rcases Finset.mem_image.mp hmem' with ⟨y, _, rfl⟩
        exact y.property
      have hnot := hno A hA_sub (Finset.finite_toSet _)
      rw [euclideanArrow_iff] at hnot
      push Not at hnot
      let eA : (s : Set S) ≃ A :=
        { toFun := fun x ↦ ⟨x.val.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.property)⟩
          invFun := fun y ↦ ⟨⟨y.val, hA_sub y.property⟩, by
            rcases Finset.mem_image.mp (Finset.mem_coe.mp y.property) with ⟨⟨z, hz⟩, hzs, hzx⟩
            have hEq : (⟨y.val, hA_sub y.property⟩ : S) = ⟨z, hz⟩ := Subtype.ext hzx.symm
            simpa [hEq] using hzs⟩
          left_inv := fun ⟨⟨x, hx⟩, hxs⟩ ↦ Subtype.ext rfl
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext rfl }
      obtain ⟨χA, hχA⟩ := hnot
      refine ⟨fun x ↦ χA (eA x), fun c T' hsub hcong hmono ↦ ?_⟩
      obtain ⟨x, hx, hne⟩ := hχA c T' hsub hcong
      exact hne (hmono x hx)
    choose g hg using hbad
    obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : S ↦ Fin r) g
    obtain ⟨c, T', hT'sub, hT'cong, hT'mono⟩ := h χ
    have hT'fin : T'.Finite := by
      rcases hT'cong with ⟨e, _⟩
      have : Finite T := hT.to_subtype
      have : Finite T' := Finite.of_equiv T e
      exact Set.toFinite T'
    let K_set : Set S := {x : S | x.val ∈ T'}
    have hK_fin : K_set.Finite := hT'fin.preimage Subtype.coe_injective.injOn
    let K : Finset S := hK_fin.toFinset
    obtain ⟨M, hKM, hagree⟩ := hχ K
    have hT'sub_M : T' ⊆ (M.image Subtype.val : Set E) := by
      intro x hx
      have hxK : (⟨x, hT'sub hx⟩ : S) ∈ K := by
        simpa [K, K_set] using hx
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hKM hxK))
    apply hg M c T' hT'sub_M hT'cong
    intro x hx
    have hxK : (⟨x, hT'sub hx⟩ : S) ∈ K := by simpa [K, K_set] using hx
    have hEq := hagree ⟨⟨x, hT'sub hx⟩, hxK⟩
    dsimp only [Set.inclusion] at hEq
    rw [← hEq]
    exact hT'mono x hx

/-! ### 2. The EGMRSS Product Theorem -/

/-- **EGMRSS Product Theorem**: if `A : Set E` and `B : Set F` are Euclidean Ramsey
configurations, then their `L²` Cartesian product `A.euclidProd B` in `WithLp 2 (E × F)` is
Euclidean Ramsey. -/
theorem IsEuclideanRamsey.euclidProd {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {A : Set E} {B : Set F} (hA : A.IsEuclideanRamsey) (hB : B.IsEuclideanRamsey) :
    (A.euclidProd B).IsEuclideanRamsey := by
  classical
  refine ⟨euclidProd_finite hA.1 hB.1, fun r hr ↦ ?_⟩
  obtain ⟨n₂, hn₂⟩ := hB.exists_dim hr
  obtain ⟨Bstar, _, hBstar_fin, hBstar_arrow⟩ :=
    EuclideanArrow.exists_finite_subset hB.1 hn₂
  have : Finite Bstar := hBstar_fin.to_subtype
  cases nonempty_fintype Bstar
  let R : ℕ := Fintype.card (Bstar → Fin r)
  have hR_pos : 1 ≤ R := by
    have : Nonempty (Bstar → Fin r) := ⟨fun _ ↦ ⟨0, hr⟩⟩
    exact Fintype.card_pos
  let eCol : (Bstar → Fin r) ≃ Fin R := Fintype.equivFin (Bstar → Fin r)
  obtain ⟨n₁, hn₁⟩ := hA.exists_dim hR_pos
  refine ⟨n₁ + n₂, ?_⟩
  let eProd := EuclideanSpace.prodEquivSum n₁ n₂
  have hcong_univ :
      (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin n₁) ×
        EuclideanSpace ℝ (Fin n₂)))).AreCongruent
        (Set.univ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) := by
    have himg : eProd '' (Set.univ : Set _) = Set.univ :=
      Set.image_univ_of_surjective eProd.surjective
    simpa [himg] using AreCongruent.of_isometry (X := Set.univ) eProd.isometry eProd.injective
  rw [← hcong_univ.euclideanArrow_left_iff, euclideanArrow_univ_iff]
  intro χ
  let χ₁ : EuclideanSpace ℝ (Fin n₁) → Fin R :=
    fun x ↦ eCol (fun y : Bstar ↦ χ (WithLp.toLp 2 (x, y.val)))
  obtain ⟨cR, A', hA'cong, hA'mono⟩ := euclideanArrow_univ_iff.mp hn₁ χ₁
  let ψ₀ : Bstar → Fin r := eCol.symm cR
  obtain ⟨c, B', hB'sub, hB'cong, hB'mono⟩ := hBstar_arrow ψ₀
  refine ⟨c, A'.euclidProd B', hA'cong.euclidProd hB'cong, fun p hp ↦ ?_⟩
  rw [mem_euclidProd_iff] at hp
  have hx1 : χ₁ p.fst = cR := hA'mono p.fst hp.1
  have hy1 : ψ₀ ⟨p.snd, hB'sub hp.2⟩ = c := hB'mono p.snd hp.2
  have hψ : (fun y : Bstar ↦ χ (WithLp.toLp 2 (p.fst, y.val))) = ψ₀ := by
    apply eCol.injective
    simpa [ψ₀] using hx1
  have hp_eq : WithLp.toLp 2 (p.fst, p.snd) = p :=
    (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))).symm_apply_apply p
  have := congrFun hψ ⟨p.snd, hB'sub hp.2⟩
  simpa [hp_eq] using this.trans hy1

private theorem isEuclideanRamsey_euclidPi_fin :
    ∀ (m : ℕ) (E : Fin m → Type*)
      [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
      (S : ∀ i, Set (E i)),
      (∀ i, (S i).IsEuclideanRamsey) → (Set.euclidPi S).IsEuclideanRamsey
  | 0, E, _, _, S, _ => by
    have : Subsingleton (PiLp 2 E) := by
      refine ⟨fun x y ↦ PiLp.ext fun i ↦ Fin.elim0 i⟩
    rcases (Set.euclidPi S).eq_empty_or_nonempty with h | h
    · rw [h]; exact isEuclideanRamsey_empty
    · obtain ⟨x₀, hx₀⟩ := h
      have hsing : Set.euclidPi S = {x₀} := by
        ext x
        exact ⟨fun _ ↦ Subsingleton.elim x x₀, fun hx ↦ hx ▸ hx₀⟩
      rw [hsing]
      exact isEuclideanRamsey_singleton x₀
  | m + 1, E, _, _, S, hS => by
    let tailE : Fin m → Type _ := fun j ↦ E j.succ
    let tailS : ∀ j : Fin m, Set (tailE j) := fun j ↦ S j.succ
    have htail : (Set.euclidPi tailS).IsEuclideanRamsey :=
      isEuclideanRamsey_euclidPi_fin m tailE tailS (fun j ↦ hS j.succ)
    have hprod : ((S 0).euclidProd (Set.euclidPi tailS)).IsEuclideanRamsey :=
      (hS 0).euclidProd htail
    let φ := EuclideanSpace.piFinSuccEquiv E
    have hcong : (Set.euclidPi S).AreCongruent ((S 0).euclidProd (Set.euclidPi tailS)) := by
      have himg : φ '' Set.euclidPi S = (S 0).euclidProd (Set.euclidPi tailS) := by
        ext p
        simp only [Set.mem_image, mem_euclidPi_iff, mem_euclidProd_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨?_, fun j ↦ ?_⟩
          · change (φ x).fst ∈ S 0
            rw [EuclideanSpace.piFinSuccEquiv_apply_fst]
            exact hx 0
          · change (φ x).snd j ∈ tailS j
            rw [EuclideanSpace.piFinSuccEquiv_apply_snd]
            exact hx j.succ
        · rintro ⟨hp0, hpt⟩
          refine ⟨φ.symm p, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i, φ.apply_symm_apply p⟩
          · rw [EuclideanSpace.piFinSuccEquiv_symm_apply_zero]
            exact hp0
          · rw [EuclideanSpace.piFinSuccEquiv_symm_apply_succ]
            exact hpt j
      simpa [himg] using AreCongruent.of_isometry (X := Set.euclidPi S) φ.isometry φ.injective
    exact hprod.of_areCongruent hcong.symm

private lemma cast_mem_pi {ι : Type*} {E : ι → Type*} {S : ∀ i, Set (E i)}
    {i₁ i₂ : ι} (h : i₁ = i₂) {x : E i₁} (hx : x ∈ S i₁) :
    cast (congrArg E h) x ∈ S i₂ := by
  subst h
  exact hx

private lemma cast_eq_of_heq {ι : Type*} {E : ι → Type*}
    {i₁ i₂ : ι} (h : i₁ = i₂) (x : E i₁) (y : E i₂) (hxy : HEq x y) :
    cast (congrArg E h) x = y := by
  subst h
  exact eq_of_heq hxy

/-- **Finite indexed product theorem**: any finite `L²` Cartesian product `Set.euclidPi S` of
Euclidean Ramsey configurations is Euclidean Ramsey. -/
theorem IsEuclideanRamsey.euclidPi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {S : ∀ i : ι, Set (E i)} (hS : ∀ i, (S i).IsEuclideanRamsey) :
    (Set.euclidPi S).IsEuclideanRamsey := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m : ℕ := Fintype.card ι
  let E' : Fin m → Type _ := fun j ↦ E (e.symm j)
  let S' : ∀ j : Fin m, Set (E' j) := fun j ↦ S (e.symm j)
  have hfin : (Set.euclidPi S').IsEuclideanRamsey :=
    isEuclideanRamsey_euclidPi_fin m E' S' (fun j ↦ hS (e.symm j))
  let toFunFn : PiLp 2 E' → PiLp 2 E := fun x ↦
    WithLp.toLp 2 (fun i ↦ cast (congrArg E (e.symm_apply_apply i)) (x (e i)))
  have hleft : ∀ (x : PiLp 2 E') (j : Fin m), toFunFn x (e.symm j) = x j := fun x j ↦
    cast_eq_of_heq (e.symm_apply_apply (e.symm j)) (x (e (e.symm j))) (x j)
      (by rw [e.apply_symm_apply])
  let ψ : PiLp 2 E' ≃ᵢ PiLp 2 E :=
    { toFun := toFunFn
      invFun := fun y ↦ WithLp.toLp 2 (fun j ↦ y (e.symm j))
      left_inv := fun x ↦ PiLp.ext fun j ↦ hleft x j
      right_inv := fun y ↦ PiLp.ext fun i ↦
        cast_eq_of_heq (e.symm_apply_apply i) (y (e.symm (e i))) (y i)
          (by rw [e.symm_apply_apply])
      isometry_toFun := by
        intro x₁ x₂
        rw [edist_dist, edist_dist, PiLp.dist_eq_sum (p := 2) (by norm_num),
          PiLp.dist_eq_sum (p := 2) (by norm_num)]
        congr 2
        exact (Fintype.sum_equiv (M := ℝ) e.symm _ _ fun j ↦ by
          rw [hleft x₁ j, hleft x₂ j]).symm }
  have himg : ψ '' Set.euclidPi S' = Set.euclidPi S := by
    ext y
    simp only [Set.mem_image, mem_euclidPi_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact cast_mem_pi (e.symm_apply_apply i) (hx (e i))
    · intro hy
      refine ⟨ψ.symm y, fun j ↦ ?_, ψ.apply_symm_apply y⟩
      exact hy (e.symm j)
  have hcong : (Set.euclidPi S').AreCongruent (Set.euclidPi S) := by
    simpa [himg] using AreCongruent.of_isometry (X := Set.euclidPi S') ψ.isometry ψ.injective
  exact hfin.of_areCongruent hcong

end Set
