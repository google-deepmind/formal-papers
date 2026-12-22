module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# P. Hall's Extension Lemma for Finitely Presented Groups

This module proves P. Hall's extension lemma for finitely presented groups
(`Group.IsFinitelyPresented` and `AddGroup.IsFinitelyPresented`) and its closure corollaries for
direct and semidirect products:

1. **Quotient form**: if `N` is a normal subgroup of `G` and both `N` and `G ⧸ N` are finitely
   presented, then `G` is finitely presented.
2. **Kernel-and-range form**: if `π : G →* Q` has both `π.ker` and `π.range` finitely presented,
   then `G` is finitely presented.
3. **Products**: direct products `G × H` and semidirect products `N ⋊[φ] Q` of finitely presented
   groups are finitely presented.

## Main declarations

* `Group.IsFinitelyPresented.of_quotient`, `Group.IsFinitelyPresented.of_ker_of_range`,
  `Group.IsFinitelyPresented.instProd`, `AddGroup.IsFinitelyPresented.instProd`,
  `Group.IsFinitelyPresented.instSemidirectProduct`: P. Hall's extension lemma and product
  closure instances.

## References

* Achyuth Jayadevan, *Finite presentations of metabelian groups: effective enumeration via
  Laurent relations*, arXiv:2609.10281 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 5. P. Hall's Extension Lemma -/

section HallExtension

@[to_additive]
private lemma mul_conj_mem_range_of_forall_of {m : ℕ} {M : Type*} [Group M]
    (f : FreeGroup (Fin m) →* M) (y : M)
    (hy : ∀ i : Fin m, y * f (FreeGroup.of i) * y⁻¹ ∈ f.range) :
    ∀ h ∈ f.range, y * h * y⁻¹ ∈ f.range := by
  rintro _ ⟨u, rfl⟩
  have hu_cl : u ∈ (⊤ : Subgroup (FreeGroup (Fin m))) := Subgroup.mem_top u
  rw [← FreeGroup.closure_range_of] at hu_cl
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu_cl
  · rintro _ ⟨i, rfl⟩; exact hy i
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂
    have hmul : y * f (u₁ * u₂) * y⁻¹ = (y * f u₁ * y⁻¹) * (y * f u₂ * y⁻¹) := by
      simp [map_mul, mul_assoc]
    exact hmul ▸ f.range.mul_mem ih₁ ih₂
  · intro u₁ _ ih₁
    have hinv : y * f u₁⁻¹ * y⁻¹ = (y * f u₁ * y⁻¹)⁻¹ := by simp [mul_assoc]
    exact hinv ▸ f.range.inv_mem ih₁

@[to_additive]
private lemma mul_normal_range_comp_inl {m k : ℕ} {K : Subgroup (FreeGroup (Fin m ⊕ Fin k))}
    [K.Normal] (cPos cNeg : Fin m × Fin k → FreeGroup (Fin m))
    (hcPos : ∀ p : Fin m × Fin k,
      FreeGroup.of (Sum.inr p.2) * FreeGroup.of (Sum.inl p.1) *
        (FreeGroup.of (Sum.inr p.2))⁻¹ * (FreeGroup.map Sum.inl (cPos p))⁻¹ ∈ K)
    (hcNeg : ∀ p : Fin m × Fin k,
      (FreeGroup.of (Sum.inr p.2))⁻¹ * FreeGroup.of (Sum.inl p.1) *
        FreeGroup.of (Sum.inr p.2) * (FreeGroup.map Sum.inl (cNeg p))⁻¹ ∈ K) :
    (((QuotientGroup.mk' K).comp (FreeGroup.map Sum.inl)).range).Normal := by
  let π := QuotientGroup.mk' K
  let ιN : FreeGroup (Fin m) →* FreeGroup (Fin m ⊕ Fin k) := FreeGroup.map Sum.inl
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
  have htop : Subgroup.map π ⊤ = ⊤ :=
    Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective K)
  rw [← htop, Subgroup.map_le_iff_le_comap, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i | j, rfl⟩
  · exact Subgroup.le_normalizer ⟨FreeGroup.of i, rfl⟩
  · change π (FreeGroup.of (Sum.inr j)) ∈ Subgroup.normalizer (π.comp ιN).range
    set y := π (FreeGroup.of (Sum.inr j))
    have hpos := mul_conj_mem_range_of_forall_of (π.comp ιN) y fun i ↦ by
      have h1 : π (FreeGroup.of (Sum.inr j) * FreeGroup.of (Sum.inl i) *
          (FreeGroup.of (Sum.inr j))⁻¹ * (ιN (cPos (i, j)))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hcPos (i, j))
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      have hπeq : y * (π.comp ιN) (FreeGroup.of i) * y⁻¹ = π (ιN (cPos (i, j))) := by
        simpa [y, ιN, mul_assoc] using h1
      exact ⟨cPos (i, j), hπeq.symm⟩
    have hneg := mul_conj_mem_range_of_forall_of (π.comp ιN) y⁻¹ fun i ↦ by
      have h1 : π ((FreeGroup.of (Sum.inr j))⁻¹ * FreeGroup.of (Sum.inl i) *
          FreeGroup.of (Sum.inr j) * (ιN (cNeg (i, j)))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hcNeg (i, j))
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      have hπeq : y⁻¹ * (π.comp ιN) (FreeGroup.of i) * y = π (ιN (cNeg (i, j))) := by
        simpa [y, ιN, mul_assoc] using h1
      exact ⟨cNeg (i, j), hπeq.symm⟩
    rw [Subgroup.mem_normalizer_iff]
    exact fun h ↦ ⟨hpos h, fun hh ↦ by simpa [mul_assoc] using hneg (y * h * y⁻¹) hh⟩

/-- **P. Hall's Extension Lemma (quotient form).** If `N` is a normal subgroup of `G` and both `N`
and `G ⧸ N` are finitely presented, then `G` is finitely presented. -/
@[to_additive /-- **P. Hall's Extension Lemma (additive quotient form).** If `N` is a normal
additive subgroup of `G` and both `N` and `G ⧸ N` are finitely presented, then `G` is finitely
presented. -/]
theorem Group.IsFinitelyPresented.of_quotient {G : Type*} [Group G] (N : Subgroup G)
    [hNnorm : N.Normal] [hN : Group.IsFinitelyPresented N]
    [hQ : Group.IsFinitelyPresented (G ⧸ N)] : Group.IsFinitelyPresented G := by
  obtain ⟨m, ψN, hψN, RN, hRNfin, hRN⟩ := hN.out
  obtain ⟨k, ψQ, hψQ, RQ, hRQfin, hRQ⟩ := hQ.out
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  choose b hb using fun j : Fin k ↦ QuotientGroup.mk'_surjective N (ψQ (FreeGroup.of j))
  let a : Fin m → G := fun i ↦ (ψN (FreeGroup.of i) : G)
  let Φ : FreeGroup (Fin m ⊕ Fin k) →* G := FreeGroup.lift (Sum.elim a b)
  let ιN : FreeGroup (Fin m) →* FreeGroup (Fin m ⊕ Fin k) := FreeGroup.map Sum.inl
  let ιQ : FreeGroup (Fin k) →* FreeGroup (Fin m ⊕ Fin k) := FreeGroup.map Sum.inr
  have hΦN : Φ.comp ιN = N.subtype.comp ψN := by ext i; simp [Φ, ιN, a]
  have hqΦQ : q.comp (Φ.comp ιQ) = ψQ := by ext j; simpa [Φ, ιQ, q] using hb j
  have hΦ_surj : Function.Surjective Φ := fun g ↦ by
    obtain ⟨wQ, hwQ⟩ := hψQ (q g)
    have hdiff : g * (Φ (ιQ wQ))⁻¹ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv]
      have hqw : q (Φ (ιQ wQ)) = ψQ wQ := DFunLike.congr_fun hqΦQ wQ
      simp [q, hqw, hwQ]
    obtain ⟨wN, hwN⟩ := hψN ⟨g * (Φ (ιQ wQ))⁻¹, hdiff⟩
    refine ⟨ιN wN * ιQ wQ, ?_⟩
    have hwN' : Φ (ιN wN) = g * (Φ (ιQ wQ))⁻¹ :=
      (DFunLike.congr_fun hΦN wN).trans (congrArg Subtype.val hwN)
    simp [map_mul, hwN']
  have hRQ_mem : ∀ s : RQ, Φ (ιQ s.val) ∈ N := fun s ↦ by
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]
    exact (DFunLike.congr_fun hqΦQ s.val).trans
      (MonoidHom.mem_ker.mp (hRQ ▸ Subgroup.subset_normalClosure s.property))
  choose uQ huQ using fun s : RQ ↦ hψN ⟨Φ (ιQ s.val), hRQ_mem s⟩
  choose cPos hcPos using fun p : Fin m × Fin k ↦
    hψN ⟨b p.2 * a p.1 * (b p.2)⁻¹, hNnorm.conj_mem _ (ψN (FreeGroup.of p.1)).property (b p.2)⟩
  choose cNeg hcNeg using fun p : Fin m × Fin k ↦
    hψN ⟨(b p.2)⁻¹ * a p.1 * b p.2, hNnorm.conj_mem' _ (ψN (FreeGroup.of p.1)).property (b p.2)⟩
  let R₁ : Set (FreeGroup (Fin m ⊕ Fin k)) := ιN '' RN
  let R₂ : Set (FreeGroup (Fin m ⊕ Fin k)) := Set.range fun s : RQ ↦ ιQ s.val * (ιN (uQ s))⁻¹
  let R₃ : Set (FreeGroup (Fin m ⊕ Fin k)) := Set.range fun p : Fin m × Fin k ↦
    FreeGroup.of (Sum.inr p.2) * FreeGroup.of (Sum.inl p.1) *
      (FreeGroup.of (Sum.inr p.2))⁻¹ * (ιN (cPos p))⁻¹
  let R₄ : Set (FreeGroup (Fin m ⊕ Fin k)) := Set.range fun p : Fin m × Fin k ↦
    (FreeGroup.of (Sum.inr p.2))⁻¹ * FreeGroup.of (Sum.inl p.1) *
      FreeGroup.of (Sum.inr p.2) * (ιN (cNeg p))⁻¹
  have : Finite RQ := hRQfin.to_subtype
  have hRfin : (R₁ ∪ R₂ ∪ R₃ ∪ R₄).Finite :=
    (((hRNfin.image ιN).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  refine Group.IsFinitelyPresented.of_surjective Φ hΦ_surj ⟨R₁ ∪ R₂ ∪ R₃ ∪ R₄, hRfin, ?_⟩
  set K := Subgroup.normalClosure (R₁ ∪ R₂ ∪ R₃ ∪ R₄)
  have hK_le : K ≤ Φ.ker := Subgroup.normalClosure_le_normal fun w hw ↦ by
    rcases hw with (((⟨r, hr, rfl⟩ | ⟨s, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · change Φ (ιN r) = 1
      have hr' : r ∈ ψN.ker := hRN ▸ Subgroup.subset_normalClosure hr
      exact (DFunLike.congr_fun hΦN r).trans (by simp [MonoidHom.mem_ker.mp hr'])
    · change Φ (ιQ s.val * (ιN (uQ s))⁻¹) = 1
      have huQ' : Φ (ιN (uQ s)) = Φ (ιQ s.val) :=
        (DFunLike.congr_fun hΦN (uQ s)).trans (congrArg Subtype.val (huQ s))
      simp [huQ']
    · change Φ _ = 1
      have hc' : Φ (ιN (cPos p)) = b p.2 * a p.1 * (b p.2)⁻¹ :=
        (DFunLike.congr_fun hΦN (cPos p)).trans (congrArg Subtype.val (hcPos p))
      simp [Φ, hc']
    · change Φ _ = 1
      have hc' : Φ (ιN (cNeg p)) = (b p.2)⁻¹ * a p.1 * b p.2 :=
        (DFunLike.congr_fun hΦN (cNeg p)).trans (congrArg Subtype.val (hcNeg p))
      simp [Φ, hc']
  refine le_antisymm hK_le fun w hw ↦ ?_
  let π : FreeGroup (Fin m ⊕ Fin k) →* FreeGroup (Fin m ⊕ Fin k) ⧸ K := QuotientGroup.mk' K
  have hπ_ker : π.ker = K := QuotientGroup.ker_mk' K
  let H : Subgroup (FreeGroup (Fin m ⊕ Fin k) ⧸ K) := (π.comp ιN).range
  have : H.Normal := mul_normal_range_comp_inl cPos cNeg
    (fun p ↦ Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨p, rfl⟩)))
    (fun p ↦ Subgroup.subset_normalClosure (Or.inr ⟨p, rfl⟩))
  let ρ := (QuotientGroup.mk' H).comp π
  let pQ : FreeGroup (Fin m ⊕ Fin k) →* FreeGroup (Fin k) :=
    FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)
  have hρ_eq : ρ = ρ.comp (ιQ.comp pQ) := by
    ext x
    cases x with
    | inl i =>
      have h1 : QuotientGroup.mk' H (π (FreeGroup.of (Sum.inl i))) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨FreeGroup.of i, rfl⟩
      simpa [ρ, pQ, ιQ] using h1
    | inr j => simp [ρ, pQ, ιQ]
  obtain ⟨u₁, hu₁⟩ : π (w * (ιQ (pQ w))⁻¹) ∈ H := by
    rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker, map_mul, map_inv]
    simpa [ρ, mul_inv_eq_one] using DFunLike.congr_fun hρ_eq w
  have hπw₁ : π w = π (ιN u₁ * ιQ (pQ w)) := by
    have h1 : π (ιN u₁) = π w * (π (ιQ (pQ w)))⁻¹ := by simpa [map_mul] using hu₁
    rw [map_mul]
    exact (eq_mul_inv_iff_mul_eq.mp h1).symm
  have hΦ_eq₁ : Φ (ιN u₁ * ιQ (pQ w)) = 1 := by
    have hdiffK : w * (ιN u₁ * ιQ (pQ w))⁻¹ ∈ K := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv]
      exact mul_inv_eq_one.mpr hπw₁
    have hdiffΦ : Φ (w * (ιN u₁ * ιQ (pQ w))⁻¹) = 1 := MonoidHom.mem_ker.mp (hK_le hdiffK)
    rwa [map_mul, map_inv, MonoidHom.mem_ker.mp hw, one_mul, inv_eq_one] at hdiffΦ
  have hpQ_ker : pQ w ∈ Subgroup.normalClosure RQ := by
    rw [hRQ, MonoidHom.mem_ker]
    have hqN : q (Φ (ιN u₁)) = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk' N]
      exact (DFunLike.congr_fun hΦN u₁) ▸ (ψN u₁).property
    calc
      ψQ (pQ w) = q (Φ (ιN u₁)) * q (Φ (ιQ (pQ w))) := by
        simp [hqN, (DFunLike.congr_fun hqΦQ (pQ w)).symm]
      _ = q (Φ (ιN u₁ * ιQ (pQ w))) := by simp [map_mul]
      _ = 1 := by simp [hΦ_eq₁]
  have hRQ_ker : Subgroup.normalClosure RQ ≤ (ρ.comp ιQ).ker :=
    Subgroup.normalClosure_le_normal fun s hs ↦ by
      have hsK : ιQ s * (ιN (uQ ⟨s, hs⟩))⁻¹ ∈ K :=
        Subgroup.subset_normalClosure (Or.inl (Or.inl (Or.inr ⟨⟨s, hs⟩, rfl⟩)))
      have hπs : π (ιQ s) = π (ιN (uQ ⟨s, hs⟩)) := by
        rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hsK
        exact hsK
      change QuotientGroup.mk' H (π (ιQ s)) = 1
      rw [hπs, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨uQ ⟨s, hs⟩, rfl⟩
  obtain ⟨u₂, hu₂⟩ : π (ιQ (pQ w)) ∈ H := by
    rw [← QuotientGroup.ker_mk' H]
    exact MonoidHom.mem_ker.mp (hRQ_ker hpQ_ker)
  have hπw₂ : π w = π (ιN (u₁ * u₂)) := by rw [hπw₁, map_mul, ← hu₂]; simp [map_mul]
  have hu₁₂_ker : u₁ * u₂ ∈ Subgroup.normalClosure RN := by
    rw [hRN, MonoidHom.mem_ker]
    have hdiffK : w * (ιN (u₁ * u₂))⁻¹ ∈ K := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv]
      exact mul_inv_eq_one.mpr hπw₂
    have hdiffΦ : Φ (w * (ιN (u₁ * u₂))⁻¹) = 1 := MonoidHom.mem_ker.mp (hK_le hdiffK)
    rw [map_mul, map_inv, MonoidHom.mem_ker.mp hw, one_mul, inv_eq_one] at hdiffΦ
    exact Subtype.ext ((DFunLike.congr_fun hΦN (u₁ * u₂)).symm.trans hdiffΦ)
  have hRN_ker : Subgroup.normalClosure RN ≤ (π.comp ιN).ker :=
    Subgroup.normalClosure_le_normal fun r hr ↦ by
      change π (ιN r) = 1
      rw [← MonoidHom.mem_ker, hπ_ker]
      exact Subgroup.subset_normalClosure (Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩)))
  rw [← hπ_ker, MonoidHom.mem_ker]
  exact hπw₂.trans (MonoidHom.mem_ker.mp (hRN_ker hu₁₂_ker))

/-- **P. Hall's Extension Lemma (homomorphism kernel-and-range form).** If `π : G →* Q` has both
`π.ker` and `π.range` finitely presented, then `G` is finitely presented. -/
@[to_additive /-- **P. Hall's Extension Lemma (additive kernel-and-range form).** If `π : G →+ Q`
has both `π.ker` and `π.range` finitely presented, then `G` is finitely presented. -/]
theorem Group.IsFinitelyPresented.of_ker_of_range {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    [Group.IsFinitelyPresented π.ker] [Group.IsFinitelyPresented π.range] :
    Group.IsFinitelyPresented G := by
  have : Group.IsFinitelyPresented (G ⧸ π.ker) :=
    Group.IsFinitelyPresented.equiv (QuotientGroup.quotientKerEquivRange π).symm
  exact Group.IsFinitelyPresented.of_quotient π.ker

namespace Group.IsFinitelyPresented

/-- The direct product of two finitely presented groups is finitely presented. -/
@[to_additive _root_.AddGroup.IsFinitelyPresented.instProd
  /-- The direct product of two finitely presented additive groups is finitely presented. -/]
instance instProd {G H : Type*} [Group G] [Group H]
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H] :
    Group.IsFinitelyPresented (G × H) := by
  let π : G × H →* H := MonoidHom.snd G H
  have eKer : G ≃* π.ker :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.property.symm)
      map_mul' := fun _ _ ↦ by ext <;> simp }
  have eRange : H ≃* π.range :=
    { toFun := fun h ↦ ⟨h, (1, h), rfl⟩
      invFun := fun y ↦ y.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : Group.IsFinitelyPresented π.ker := Group.IsFinitelyPresented.equiv eKer
  have : Group.IsFinitelyPresented π.range := Group.IsFinitelyPresented.equiv eRange
  exact Group.IsFinitelyPresented.of_ker_of_range π

/-- Any semidirect product `N ⋊[φ] Q` of finitely presented groups `N` and `Q` is finitely
presented. -/
instance instSemidirectProduct {N Q : Type*} [Group N] [Group Q]
    [Group.IsFinitelyPresented N] [Group.IsFinitelyPresented Q] (φ : Q →* MulAut N) :
    Group.IsFinitelyPresented (N ⋊[φ] Q) := by
  let π : N ⋊[φ] Q →* Q := SemidirectProduct.rightHom
  have eKer : N ≃* π.ker :=
    { toFun := fun n ↦ ⟨SemidirectProduct.inl n, by simp [π]⟩
      invFun := fun x ↦ x.val.left
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (SemidirectProduct.ext rfl x.property.symm)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul SemidirectProduct.inl _ _) }
  have eRange : Q ≃* π.range :=
    { toFun := fun q ↦ ⟨q, SemidirectProduct.inr q, by simp [π]⟩
      invFun := fun y ↦ y.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : Group.IsFinitelyPresented π.ker := Group.IsFinitelyPresented.equiv eKer
  have : Group.IsFinitelyPresented π.range := Group.IsFinitelyPresented.equiv eRange
  exact Group.IsFinitelyPresented.of_ker_of_range π

end Group.IsFinitelyPresented

end HallExtension

end
