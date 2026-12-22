/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Singular.CompactSupport.SymmetricPower

import PaperLib.AlgebraicTopology.Singular.CompactSupport.FirstCoordStratum

/-!
# Macdonald's formula for compactly supported Euler characteristics of symmetric powers

For every locally closed semialgebraic space `X`
(`PaperLib.TopCat.IsLocallyClosedSemialgebraic X`), this module proves **Macdonald's formula** for
the compactly supported Euler characteristics of its symmetric powers `Sym X m`, combining the
product relation `symEulerSeries Y * symEulerSeries (ℝ × Y) = 1` from
`PaperLib.AlgebraicTopology.Singular.CompactSupport.FirstCoordStratum` with triangulation
(`PaperLib.TopCat.powerSeries_sym_of_pi_real`).

## Main results

* `PaperLib.TopCat.powerSeries_compactSupportEulerChar_sym`:
  `symEulerSeries X = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X)` in `ℤ⟦X⟧`.
* `PaperLib.TopCat.compactSupportEulerChar_sym`:
  `compactSupportEulerChar (Sym X m) = Ring.multichoose (compactSupportEulerChar X) m`.

## References

* I. G. Macdonald, *The Poincaré polynomial of a symmetric product*, Math. Proc. Cambridge Philos.
  Soc. **58** (1962), 563–568, DOI `10.1017/s0305004100040573`.
* B. Iversen, *Cohomology of Sheaves*, Springer, 1986, DOI `10.1007/978-3-642-82783-9`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* L. van den Dries, *Tame Topology and o-Minimal Structures*, Cambridge University Press, 1998,
  DOI `10.1017/cbo9780511525919`.
* Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*,
  arXiv:2011.05572 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib

open Set TopologicalSpace Topology TauCeti

namespace TopCat

private theorem coeff_pow_series_no_const (a : ℕ → ℤ) :
    let G : PowerSeries ℤ := PowerSeries.mk fun k ↦ if k = 0 then 0 else a k
    ∀ (s j : ℕ), PowerSeries.coeff j (G ^ s) =
      ∑ m : SymComp j s, ∏ i : Fin s, a (m.val i) := by
  classical
  intro G s
  induction s with
  | zero =>
    intro j
    rw [pow_zero]
    rcases j with _ | j
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one]
      let m0 : SymComp 0 0 := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩
      have _ : Unique (SymComp 0 0) :=
        { default := m0
          uniq m := SymComp.ext (funext fun i ↦ Fin.elim0 i) }
      rw [Finset.univ_unique, Finset.sum_singleton]
      simp
    · rw [PowerSeries.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have _ : IsEmpty (SymComp (j + 1) 0) :=
        ⟨fun m ↦ by have h := m.sum_eq; simp at h⟩
      exact (Finset.sum_of_isEmpty _).symm
  | succ s ih =>
    intro j
    rw [pow_succ, PowerSeries.coeff_mul]
    simp_rw [ih]
    let splitEquiv : SymComp j (s + 1) ≃
        Σ p : Finset.antidiagonal j, {k : Fin (j + 1) // 1 ≤ k.val ∧ k.val = p.val.2} ×
          SymComp p.val.1 s :=
      { toFun m :=
          let j' := ∑ i : Fin s, m.val i.castSucc
          let k := m.val (Fin.last s)
          have hsum : j' + k = j := by
            have h := m.sum_eq; rwa [Fin.sum_univ_castSucc] at h
          ⟨⟨(j', k), Finset.mem_antidiagonal.mpr hsum⟩,
            ⟨⟨k, Nat.lt_succ_of_le (by omega)⟩, m.pos (Fin.last s), rfl⟩,
            ⟨fun i ↦ m.val i.castSucc, fun i ↦ m.pos i.castSucc, rfl⟩⟩
        invFun q :=
          ⟨Fin.snoc q.2.2.val q.2.1.val.val,
            Fin.lastCases (Fin.snoc_last _ _ ▸ q.2.1.property.1)
              (fun i ↦ Fin.snoc_castSucc _ _ _ ▸ q.2.2.pos i), by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [q.2.2.sum_eq, q.2.1.property.2]
            exact Finset.mem_antidiagonal.mp q.1.property⟩
        left_inv m := SymComp.ext (Fin.snoc_init_self m.val)
        right_inv := by
          rintro ⟨⟨⟨j', k⟩, hp⟩, ⟨⟨k', hklt⟩, hk1, hk2⟩, ⟨m', hm1, hm2⟩⟩
          simp only [Finset.mem_antidiagonal] at hp
          dsimp only at hk2 hm2
          subst hk2
          have hj' : (∑ i : Fin s, (Fin.snoc m' k' : Fin (s + 1) → ℕ) i.castSucc) = j' := by
            simpa using hm2
          subst hj'
          have hpair : ∀ (p₁ p₂ : Finset.antidiagonal j), p₁ = p₂ →
              ∀ (x₁ : {k : Fin (j + 1) // 1 ≤ k.val ∧ k.val = p₁.val.2} × SymComp p₁.val.1 s)
                (x₂ : {k : Fin (j + 1) // 1 ≤ k.val ∧ k.val = p₂.val.2} × SymComp p₂.val.1 s),
                x₁.1.val = x₂.1.val → x₁.2.val = x₂.2.val →
                (⟨p₁, x₁⟩ : Σ p : Finset.antidiagonal j,
                  {k : Fin (j + 1) // 1 ≤ k.val ∧
                      k.val = p.val.2} × SymComp p.val.1 s) = ⟨p₂, x₂⟩ := by
            rintro p₁ _ rfl x₁ x₂ h1 h2
            exact congrArg (Sigma.mk p₁) (Prod.ext (Subtype.ext h1) (SymComp.ext h2))
          exact hpair _ _
            (Subtype.ext (Prod.ext
              (rfl : (∑ i : Fin s, (Fin.snoc m' k' : Fin (s + 1) → ℕ) i.castSucc) = _)
              (by simp)))
            _ _ (by simp) (funext fun i ↦ by simp) }
    rw [← Finset.sum_coe_sort (Finset.antidiagonal j)]
    have hinner : ∀ p : Finset.antidiagonal j,
        (∑ m : SymComp p.val.1 s, ∏ i : Fin s, a (m.val i)) * PowerSeries.coeff p.val.2 G =
          ∑ y : {k : Fin (j + 1) // 1 ≤ k.val ∧ k.val = p.val.2} × SymComp p.val.1 s,
            (∏ i : Fin s, a (y.2.val i)) * PowerSeries.coeff p.val.2 G := by
      intro p
      by_cases hp0 : p.val.2 = 0
      · have hcoeff0 : PowerSeries.coeff p.val.2 G = 0 := by simp [G, hp0]
        have _ : IsEmpty ({k : Fin (j + 1) // 1 ≤ k.val ∧ k.val = p.val.2} × SymComp p.val.1 s) :=
          ⟨fun y ↦ by have := y.1.property.1; have := y.1.property.2; omega⟩
        simp [hcoeff0]
      · have hp_eq := Finset.mem_antidiagonal.mp p.property
        have hplt : p.val.2 < j + 1 := by omega
        have _ : Unique {k : Fin (j + 1) // 1 ≤ k.val ∧ k.val = p.val.2} :=
          { default := ⟨⟨p.val.2, hplt⟩, Nat.pos_of_ne_zero hp0, rfl⟩
            uniq x := Subtype.ext (Fin.ext x.property.2) }
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_mul]
    simp_rw [hinner]
    rw [← Fintype.sum_sigma', ← Equiv.sum_comp splitEquiv]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [splitEquiv, Equiv.coe_fn_mk]
    have hcoeff_last : PowerSeries.coeff (m.val (Fin.last s)) G = a (m.val (Fin.last s)) := by
      have hpos : m.val (Fin.last s) ≠ 0 := by have := m.pos (Fin.last s); omega
      simp [G, hpos]
    rw [hcoeff_last, Fin.prod_univ_castSucc]

private theorem powerSeries_sym_prod_real
    {Y : Type} [TopologicalSpace Y] (hY : IsLocallyClosedSemialgebraic Y) :
    symEulerSeries Y * symEulerSeries (ℝ × Y) = 1 := by
  classical
  let a : ℕ → ℤ := fun k ↦ compactSupportEulerChar (Sym Y k)
  let G : PowerSeries ℤ := PowerSeries.mk fun k ↦ if k = 0 then 0 else a k
  have hY_eq : symEulerSeries Y = 1 + G := by
    ext k
    rcases k with _ | k
    · rw [coeff_symEulerSeries, compactSupportEulerChar_sym_zero]
      simp [G]
    · simp [G, PowerSeries.coeff_one]; dsimp [a]
  obtain ⟨n₁, S₁, T₁, hS₁c, hS₁sa, hT₁sub, hT₁cl, hT₁sa, ⟨Φ₁⟩⟩ :=
    isLocallyClosedSemialgebraic_real
  obtain ⟨n₀, S₀, T₀, hS₀c, hS₀sa, hT₀sub, hT₀cl, hT₀sa, ⟨Φ₀⟩⟩ :=
    ‹IsLocallyClosedSemialgebraic Y›
  let eSum : Fin n₁ ⊕ Fin n₀ ≃ Fin (n₁ + n₀) := finSumFinEquiv
  let joinFn : (Fin n₁ → ℝ) → (Fin n₀ → ℝ) → (Fin (n₁ + n₀) → ℝ) := fun x y k ↦
    Sum.elim x y (eSum.symm k)
  have hjoin_cont : Continuous fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2 :=
    continuous_pi fun k ↦ by
      rcases h : eSum.symm k with i | j <;> simp only [joinFn, h, Sum.elim_inl, Sum.elim_inr]
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
  have hjoin_inj : Function.Injective fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2 := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · have h := congrFun hEq (eSum (Sum.inl i))
      simpa [joinFn] using h
    · have h := congrFun hEq (eSum (Sum.inr j))
      simpa [joinFn] using h
  let S : Set (Fin (n₁ + n₀) → ℝ) := (fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2) ''
    (S₁ ×ˢ S₀)
  let T : Set (Fin (n₁ + n₀) → ℝ) := (fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2) ''
    ((T₁ ×ˢ S₀) ∪ (S₁ ×ˢ T₀))
  have hScomp : IsCompact S := (hS₁c.prod hS₀c).image hjoin_cont
  have hTcomp : IsCompact T :=
    (((hS₁c.of_isClosed_subset hT₁cl hT₁sub).prod hS₀c).union
      (hS₁c.prod (hS₀c.of_isClosed_subset hT₀cl hT₀sub))).image hjoin_cont
  have hTclosed : IsClosed T := hTcomp.isClosed
  have hTsub : T ⊆ S := Set.image_mono
    (Set.union_subset (Set.prod_mono_left hT₁sub) (Set.prod_mono_right hT₀sub))
  have hprod_sa : ∀ {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₀ → ℝ)},
      IsSemialgebraic A → IsSemialgebraic B →
      IsSemialgebraic ((fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2) '' (A ×ˢ B)) := by
    intro A B hA hB
    have heq : ((fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2) '' (A ×ˢ B)) =
        ((fun z : Fin (n₁ + n₀) → ℝ ↦ fun i : Fin n₁ ↦ z (eSum (Sum.inl i))) ⁻¹' A) ∩
        ((fun z : Fin (n₁ + n₀) → ℝ ↦ fun j : Fin n₀ ↦ z (eSum (Sum.inr j))) ⁻¹' B) := by
      ext z
      simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · convert hx using 1; ext i; simp [joinFn]
        · convert hy using 1; ext j; simp [joinFn]
      · rintro ⟨hzA, hzB⟩
        refine ⟨fun i ↦ z (eSum (Sum.inl i)), fun j ↦ z (eSum (Sum.inr j)), ⟨hzA, hzB⟩, ?_⟩
        ext k
        rcases h : eSum.symm k with i | j
        · have hk : eSum (Sum.inl i) = k := by rw [← h, eSum.apply_symm_apply]
          simp [joinFn, h, hk]
        · have hk : eSum (Sum.inr j) = k := by rw [← h, eSum.apply_symm_apply]
          simp [joinFn, h, hk]
    rw [heq]
    exact (hA.preimage_comp fun i ↦ eSum (Sum.inl i)).inter
      (hB.preimage_comp fun j ↦ eSum (Sum.inr j))
  have hSsa : IsSemialgebraic S := hprod_sa hS₁sa hS₀sa
  have hTsa : IsSemialgebraic T := by
    dsimp only [T]
    rw [Set.image_union]
    exact (hprod_sa hT₁sa hS₀sa).union (hprod_sa hS₁sa hT₀sa)
  have hdiff_eq : (fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2) ''
      ((S₁ \ T₁) ×ˢ (S₀ \ T₀)) = S \ T := by
    have hset : (S₁ \ T₁) ×ˢ (S₀ \ T₀) = (S₁ ×ˢ S₀) \ ((T₁ ×ˢ S₀) ∪ (S₁ ×ˢ T₀)) := by
      ext ⟨x, y⟩; simp only [Set.mem_prod, Set.mem_sdiff, Set.mem_union]; tauto
    rw [hset, Set.image_sdiff hjoin_inj]
  let joinSub : ↥((S₁ \ T₁) ×ˢ (S₀ \ T₀)) → ↥(S \ T) :=
    fun q ↦ ⟨joinFn q.val.1 q.val.2, hdiff_eq ▸ ⟨q.val, q.property, rfl⟩⟩
  have hjoin_comp_id :
      ((fun z : Fin (n₁ + n₀) → ℝ ↦
        (fun i ↦ z (eSum (Sum.inl i)), fun j ↦ z (eSum (Sum.inr j)))) ∘
        fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2) = id :=
    funext fun ⟨x, y⟩ ↦ Prod.ext (funext fun i ↦ by simp [joinFn])
      (funext fun j ↦ by simp [joinFn])
  have hjoin_emb_full : Topology.IsEmbedding
      (fun p : (Fin n₁ → ℝ) × (Fin n₀ → ℝ) ↦ joinFn p.1 p.2) :=
    Topology.IsEmbedding.of_comp hjoin_cont
      ((continuous_pi fun i ↦ continuous_apply _).prodMk
        (continuous_pi fun j ↦ continuous_apply _))
      (hjoin_comp_id ▸ Topology.IsEmbedding.id)
  have hjoinSub_emb : Topology.IsEmbedding joinSub :=
    (hjoin_emb_full.comp Topology.IsEmbedding.subtypeVal).codRestrict (S \ T)
      (fun q ↦ hdiff_eq ▸ ⟨q.val, q.property, rfl⟩)
  have hjoinSub_surj : Function.Surjective joinSub := by
    rintro ⟨z, hz⟩
    rw [← hdiff_eq] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨⟨q, hq⟩, rfl⟩
  let joinSubEquiv : ↥((S₁ \ T₁) ×ˢ (S₀ \ T₀)) ≃ ↥(S \ T) :=
    Equiv.ofBijective joinSub ⟨hjoinSub_emb.injective, hjoinSub_surj⟩
  let joinSubHomeo : ↥((S₁ \ T₁) ×ˢ (S₀ \ T₀)) ≃ₜ ↥(S \ T) :=
    { toEquiv := joinSubEquiv
      continuous_toFun := hjoinSub_emb.continuous
      continuous_invFun := hjoinSub_emb.isInducing.continuous_iff.mpr (by
        have hcomp : joinSub ∘ joinSubEquiv.invFun = id :=
          funext fun z ↦ joinSubEquiv.apply_symm_apply z
        rw [hcomp]
        exact continuous_id) }
  let Φ : ℝ × Y ≃ₜ ↥(S \ T) :=
    (Φ₁.prodCongr Φ₀).trans ((Homeomorph.Set.prod (S₁ \ T₁) (S₀ \ T₀)).symm.trans joinSubHomeo)
  ext j
  rcases j with _ | j
  · have hc0 : ∀ (Z : Type) [TopologicalSpace Z],
        PowerSeries.constantCoeff (symEulerSeries Z) = 1 := fun Z _ ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_symEulerSeries,
        compactSupportEulerChar_sym_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hc0 Y, hc0 (ℝ × Y), mul_one, map_one]
  · have hj0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
    simp only [PowerSeries.coeff_one, hj0, ↓reduceIte]
    have hPhi_inl : ∀ (u : ↥(S \ T)) (l : Fin n₁),
        u.val (eSum (Sum.inl l)) = (Φ₁ (Φ.symm u).1).val l := by
      intro u l
      let q := joinSubHomeo.symm u
      have huq : joinSub q = u := joinSubHomeo.apply_symm_apply u
      have hq1 : Φ₁ (Φ.symm u).1 = ⟨q.val.1, q.property.1⟩ :=
          Φ₁.apply_symm_apply ⟨q.val.1, q.property.1⟩
      rw [hq1, ← huq]
      simp [joinSub, joinFn]
    have hchi_prod : ∀ q : ℕ, compactSupportEulerChar (Sym (ℝ × Y) (q + 1)) =
        ∑ r ∈ Finset.range (q + 1), (-1 : ℤ) ^ (r + 1) *
          ∑ m : SymComp (q + 1) (r + 1),
            ∏ i : Fin (r + 1), compactSupportEulerChar (Sym Y (m.val i)) := by
      intro q
      obtain ⟨N, S', T', hS'c, hS'sa, hT'sub, hT'cl, hT'sa, Ψ₀, hΨ₀⟩ :=
        symModel hScomp hSsa hTsub hTclosed hTsa (q + 1)
      let Ψ : Sym (ℝ × Y) (q + 1) ≃ₜ ↥(S' \ T') := (Homeomorph.symCongr Φ (q + 1)).trans Ψ₀
      have hF_sa : ∀ r : ℕ, IsSemialgebraic (Subtype.val '' (Ψ '' fstCardFilter Y (q + 1) r)) := by
        intro r
        let R : Set (Fin (q + 1) × Fin (n₁ + n₀) → ℝ) :=
          ⋃ α : Fin (q + 1) → Fin r, ⋂ i₁ : Fin (q + 1), ⋂ i₂ : Fin (q + 1),
            ⋂ (_ : Fin (if α i₁ = α i₂ then 1 else 0)), ⋂ l : Fin n₁,
              {x : Fin (q + 1) × Fin (n₁ + n₀) → ℝ |
                x (i₁, eSum (Sum.inl l)) = x (i₂, eSum (Sum.inl l))}
        have hR_sa : IsSemialgebraic R := by
          refine IsSemialgebraic.iUnion fun α ↦
            IsSemialgebraic.iInter fun i₁ ↦ IsSemialgebraic.iInter fun i₂ ↦
              IsSemialgebraic.iInter fun _ ↦ IsSemialgebraic.iInter fun l ↦ ?_
          have hset : {x : Fin (q + 1) × Fin (n₁ + n₀) → ℝ |
              x (i₁, eSum (Sum.inl l)) = x (i₂, eSum (Sum.inl l))} =
              {x | MvPolynomial.eval x (MvPolynomial.X (i₁, eSum (Sum.inl l))) =
                MvPolynomial.eval x (MvPolynomial.X (i₂, eSum (Sum.inl l)))} := by
            ext x; simp
          rw [hset]
          exact isSemialgebraic_eval_eq (MvPolynomial.X (i₁, eSum (Sum.inl l)))
            (MvPolynomial.X (i₂, eSum (Sum.inl l)))
        have hR_inv : ∀ (σ : Equiv.Perm (Fin (q + 1)))
            (x : Fin (q + 1) × Fin (n₁ + n₀) → ℝ),
            x ∈ R → (fun p ↦ x (σ⁻¹ p.1, p.2)) ∈ R := by
          intro σ x hx
          simp only [R, mem_iUnion, mem_iInter, mem_ofPred_eq] at hx ⊢
          obtain ⟨α, hα⟩ := hx
          refine ⟨fun i ↦ α (σ⁻¹ i), fun i₁ i₂ hEq l ↦ ?_⟩
          have hEq' : α (σ⁻¹ i₁) = α (σ⁻¹ i₂) := by
            have h0 := hEq.isLt
            dsimp only at h0
            split_ifs at h0 with h
            · exact h
            · omega
          exact hα (σ⁻¹ i₁) (σ⁻¹ i₂) ⟨0, by split_ifs; omega⟩ l
        have himg_eq : (Homeomorph.symCongr Φ (q + 1)) '' fstCardFilter Y (q + 1) r =
            {w : Sym ↥(S \ T) (q + 1) |
              ∃ f : Fin (q + 1) → ↥(S \ T), Sym.ofFn f = w ∧
                (fun p : Fin (q + 1) × Fin (n₁ + n₀) ↦ (f p.1).val p.2) ∈ R} := by
          ext w
          obtain ⟨f, rfl⟩ := Sym.ofFn_surjective w
          simp only [mem_image, mem_ofPred_eq]
          refine ⟨?_, ?_⟩
          · rintro ⟨s, hs, hsw⟩
            have hs' : s = Sym.ofFn fun i ↦ Φ.symm (f i) := by
              apply (Homeomorph.symCongr Φ (q + 1)).injective
              rw [hsw, Homeomorph.symCongr_apply, Sym.map_ofFn]
              congr 1; exact funext fun i ↦ (Φ.apply_symm_apply (f i)).symm
            rw [hs', mem_fstCardFilter_ofFn] at hs
            obtain ⟨α, hα⟩ := hs
            refine ⟨f, rfl, ?_⟩
            simp only [R, mem_iUnion, mem_iInter, mem_ofPred_eq]
            refine ⟨α, fun i₁ i₂ hEq l ↦ ?_⟩
            have hEq' : α i₁ = α i₂ := by
              have h0 := hEq.isLt
              split_ifs at h0 with h
              · exact h
              · omega
            rw [hPhi_inl (f i₁) l, hPhi_inl (f i₂) l, hα i₁ i₂ hEq']
          · rintro ⟨g, hg, hgR⟩
            refine ⟨Sym.ofFn fun i ↦ Φ.symm (f i), ?_, ?_⟩
            · rw [mem_fstCardFilter_ofFn]
              simp only [R, mem_iUnion, mem_iInter, mem_ofPred_eq] at hgR
              obtain ⟨α, hα⟩ := hgR
              obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hg
              refine ⟨fun i ↦ α (σ i), fun i₁ i₂ hEq ↦ ?_⟩
              apply Φ₁.injective
              apply Subtype.ext
              ext l
              have hl := hα (σ i₁) (σ i₂) ⟨0, by split_ifs <;> omega⟩ l
              have h1 : g (σ i₁) = f i₁ := congrFun hσ i₁
              have h2 : g (σ i₂) = f i₂ := congrFun hσ i₂
              rw [h1, h2, hPhi_inl (f i₁) l, hPhi_inl (f i₂) l] at hl
              exact hl
            · rw [Homeomorph.symCongr_apply, Sym.map_ofFn]
              congr 1; exact funext fun i ↦ Φ.apply_symm_apply (f i)
        have hcomp_img : Subtype.val '' (Ψ '' fstCardFilter Y (q + 1) r) =
            Subtype.val ''
              (Ψ₀ '' ((Homeomorph.symCongr Φ (q + 1)) '' fstCardFilter Y (q + 1) r)) := by
          simp [Ψ, Set.image_image]
        rw [hcomp_img, himg_eq]
        exact hΨ₀ R hR_sa hR_inv
      have hstep : ∀ r ∈ Finset.range (q + 1),
          compactSupportEulerChar ↥(fstCardFilter Y (q + 1) (r + 1)) -
            compactSupportEulerChar ↥(fstCardFilter Y (q + 1) r) =
          (-1 : ℤ) ^ (r + 1) *
            ∑ m : SymComp (q + 1) (r + 1),
              ∏ i : Fin (r + 1), compactSupportEulerChar (Sym Y (m.val i)) := by
        intro r _
        have hdiff := compactSupportEulerChar_sdiff_of_isClosed_semialgebraic
          hS'c hS'sa hT'sub hT'cl hT'sa Ψ
          (fstCardFilter_mono Y (q + 1) (Nat.le_succ r))
          (isClosed_fstCardFilter Y (q + 1) (r + 1))
          (isClosed_fstCardFilter Y (q + 1) r)
          (hF_sa (r + 1)) (hF_sa r)
        rw [hdiff, add_sub_cancel_left, compactSupportEulerChar_sdiff_fstCardFilter hY (q + 1) r]
      have htele := Finset.sum_range_sub
        (fun r ↦ compactSupportEulerChar ↥(fstCardFilter Y (q + 1) r)) (q + 1)
      have hself_eq : ↥(fstCardFilter Y (q + 1) (q + 1)) ≃ₜ Sym (ℝ × Y) (q + 1) :=
        (Homeomorph.setCongr (fstCardFilter_self Y (q + 1))).trans
          (Homeomorph.Set.univ (Sym (ℝ × Y) (q + 1)))
      have hemp0 : IsEmpty ↥(fstCardFilter Y (q + 1) 0) :=
        ⟨fun x ↦ (fstCardFilter_zero Y (Nat.succ_pos q) ▸ x.property :
          x.val ∈ (∅ : Set (Sym (ℝ × Y) (q + 1))))⟩
      calc compactSupportEulerChar (Sym (ℝ × Y) (q + 1))
          = compactSupportEulerChar ↥(fstCardFilter Y (q + 1) (q + 1)) -
              compactSupportEulerChar ↥(fstCardFilter Y (q + 1) 0) := by
            rw [Homeomorph.compactSupportEulerChar_eq hself_eq,
              @compactSupportEulerChar_of_isEmpty _ _ hemp0, sub_zero]
        _ = ∑ r ∈ Finset.range (q + 1),
              (compactSupportEulerChar ↥(fstCardFilter Y (q + 1) (r + 1)) -
                compactSupportEulerChar ↥(fstCardFilter Y (q + 1) r)) := htele.symm
        _ = _ := Finset.sum_congr rfl hstep
    have hG_coeff := coeff_pow_series_no_const a
    have hG_const : PowerSeries.constantCoeff G = 0 := by simp [G]
    have hG_pow_zero : ∀ (M k : ℕ), k < M → PowerSeries.coeff k (G ^ M) = 0 := by
      intro M
      induction M with
      | zero => intro k hk; omega
      | succ M ihM =>
        intro k hk
        rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp [hG_const]
        · rw [ihM p (by omega), zero_mul]
    have hgeom : (1 + G) * ∑ s ∈ Finset.range (j + 2), (-1 : ℤ) ^ s • G ^ s =
        1 - (-1 : ℤ) ^ (j + 2) • G ^ (j + 2) := by
      induction j + 2 with
      | zero => simp
      | succ M ihM =>
        rw [Finset.sum_range_succ, mul_add, ihM]
        have hstep_alg : (1 + G) * ((-1 : ℤ) ^ M • G ^ M) =
            (-1 : ℤ) ^ M • G ^ M - (-1 : ℤ) ^ (M + 1) • G ^ (M + 1) := by
          rw [pow_succ, pow_succ', mul_smul_comm, add_mul, one_mul, mul_neg, mul_one,
            neg_smul, sub_neg_eq_add, smul_add]
        rw [hstep_alg]
        abel
    have hcoeff_geom : PowerSeries.coeff (j + 1)
        ((1 + G) * ∑ s ∈ Finset.range (j + 2), (-1 : ℤ) ^ s • G ^ s) = 0 := by
      rw [hgeom, map_sub, PowerSeries.coeff_one, map_smul,
        hG_pow_zero (j + 2) (j + 1) (by omega), smul_zero, sub_zero]
      simp
    have hcoeff_prod : PowerSeries.coeff (j + 1) (symEulerSeries Y * symEulerSeries (ℝ × Y)) =
        PowerSeries.coeff (j + 1)
          ((1 + G) * ∑ s ∈ Finset.range (j + 2), (-1 : ℤ) ^ s • G ^ s) := by
      rw [hY_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      congr 1
      rw [map_sum]
      rcases q with _ | r
      · rw [Finset.sum_eq_single 0]
        · rw [coeff_symEulerSeries, compactSupportEulerChar_sym_zero]
          simp
        · intro s _ hs0
          rw [map_smul, hG_pow_zero s 0 (Nat.pos_of_ne_zero hs0), smul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
      · have hsub : Finset.image (· + 1) (Finset.range (r + 1)) ⊆ Finset.range (j + 2) := by
          intro s hs
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          rw [Finset.mem_range] at ht ⊢
          omega
        rw [← Finset.sum_subset hsub (fun s _ hsnot ↦ by
          rcases s with _ | t
          · rw [pow_zero, one_smul, pow_zero, PowerSeries.coeff_one]
            simp
          · have ht_ge : r + 1 ≤ t := by
              by_contra hlt
              exact hsnot (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
            rw [map_smul, hG_pow_zero (t + 1) (r + 1) (by omega), smul_zero])]
        rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
        simp only [coeff_symEulerSeries, hchi_prod r]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, smul_eq_mul, hG_coeff (t + 1) (r + 1)]
    rw [hcoeff_prod, hcoeff_geom]

private theorem powerSeries_sym_pi_real (d : ℕ) :
    symEulerSeries (Fin d → ℝ) =
      PowerSeries.invOneSubPowBinomial (compactSupportEulerChar (Fin d → ℝ)) := by
  induction d with
  | zero =>
    ext m
    rw [coeff_symEulerSeries, PowerSeries.coeff_invOneSubPowBinomial,
      compactSupportEulerChar_pi_real, pow_zero, Ring.multichoose_one]
    let _ : Unique (Sym (Fin 0 → ℝ) m) :=
      { default := Sym.ofFn fun _ ↦ default
        uniq s := by
          obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
          exact congrArg Sym.ofFn (Subsingleton.elim _ _) }
    exact compactSupportEulerChar_of_unique (Sym (Fin 0 → ℝ) m)
  | succ d ih =>
    have hmul := powerSeries_sym_prod_real (isLocallyClosedSemialgebraic_pi_real d)
    let eSucc : (Fin (d + 1) → ℝ) ≃ₜ ℝ × (Fin d → ℝ) :=
      { toFun f := (f 0, fun i ↦ f i.succ), invFun p := Fin.cons p.1 p.2,
        left_inv f := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
        right_inv p := Prod.ext rfl (funext fun _ ↦ rfl),
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ),
        continuous_invFun := continuous_pi fun j ↦
          Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j }
    have heq : symEulerSeries (Fin (d + 1) → ℝ) = symEulerSeries (ℝ × (Fin d → ℝ)) := by
      ext m
      simp only [coeff_symEulerSeries]
      exact Homeomorph.compactSupportEulerChar_eq (Homeomorph.symCongr eSucc m)
    have hχ : compactSupportEulerChar (Fin (d + 1) → ℝ) =
        -compactSupportEulerChar (Fin d → ℝ) := by
      rw [compactSupportEulerChar_pi_real, compactSupportEulerChar_pi_real, pow_succ', neg_one_mul]
    rw [heq, hχ]
    calc symEulerSeries (ℝ × (Fin d → ℝ))
        = (PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar (Fin d → ℝ)) *
            PowerSeries.invOneSubPowBinomial (compactSupportEulerChar (Fin d → ℝ))) *
              symEulerSeries (ℝ × (Fin d → ℝ)) := by
            rw [PowerSeries.invOneSubPowBinomial_neg_mul, one_mul]
      _ = PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar (Fin d → ℝ)) *
            (symEulerSeries (Fin d → ℝ) * symEulerSeries (ℝ × (Fin d → ℝ))) := by
            rw [ih, mul_assoc]
      _ = PowerSeries.invOneSubPowBinomial (-compactSupportEulerChar (Fin d → ℝ)) := by
            rw [hmul, mul_one]

/-- **Macdonald's formula (generating series)**: for every locally closed semialgebraic space `X`,
`∑ m, χ_c(Sym X m) X^m = (1 - X)^(-χ_c(X))` in `ℤ⟦X⟧`. -/
theorem powerSeries_compactSupportEulerChar_sym {X : Type} [TopologicalSpace X]
    (hX : IsLocallyClosedSemialgebraic X) :
    symEulerSeries X = PowerSeries.invOneSubPowBinomial (compactSupportEulerChar X) :=
  powerSeries_sym_of_pi_real powerSeries_sym_pi_real hX

/-- **Macdonald's formula**: for every locally closed semialgebraic space `X` and every `m : ℕ`,
`χ_c(Sym X m) = Ring.multichoose (χ_c(X)) m`. -/
theorem compactSupportEulerChar_sym {X : Type} [TopologicalSpace X]
    (hX : IsLocallyClosedSemialgebraic X) (m : ℕ) :
    compactSupportEulerChar (Sym X m) = Ring.multichoose (compactSupportEulerChar X) m := by
  have h := congrArg (PowerSeries.coeff m) (powerSeries_compactSupportEulerChar_sym hX)
  simpa using h

end TopCat

end PaperLib
