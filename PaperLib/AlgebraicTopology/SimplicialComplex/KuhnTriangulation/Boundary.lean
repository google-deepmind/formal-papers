module

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Pseudomanifold

/-!
# Top-Hyperplane Boundary Bijection for the Freudenthal–Kuhn Complex

Embedding and projection maps `cumulativeGridPointSnoc` and `cumulativeGridPointInit` between
cumulative simplex grids $V_{d, N}$ and $V_{d + 1, N}$, preservation and vanishing of integer
barycentric weights on the top hyperplane $w_N(z)(d + 1) = 0$, and the explicit bijection
`kuhnTopBoundaryEquiv` identifying $d$-simplices of $\mathcal{K}_{d, N}$ with top-hyperplane
boundary $(d + 1)$-ridges of $\mathcal{K}_{d + 1, N}$.

## Main declarations

- `cumulativeGridPointSnoc`, `cumulativeGridPointInit`, `cumulativeGridPointInit_snoc`,
  `cumulativeGridPointSnoc_injective`, `cumulativeGridPointSnoc_init_of_weight_last_eq_zero`:
  appending $N$ at the final coordinate and projecting it away.
- `kuhnBarycentricWeight_cumulativeGridPointSnoc_castSucc`,
  `kuhnBarycentricWeight_cumulativeGridPointSnoc_last`: barycentric-weight behavior under
  `cumulativeGridPointSnoc`.
- `PreAbstractSimplicialComplex.isBoundaryRidge_image_snoc_iff`, `kuhnTopBoundaryEquiv`:
  characterization and explicit bijection between $d$-simplices of $\mathcal{K}_{d, N}$ and
  top-hyperplane boundary $(d + 1)$-ridges of $\mathcal{K}_{d + 1, N}$.
-/

@[expose] public section

section TopBoundaryBijection

/-- Appending $N$ at the final coordinate embeds $V_{d, N}$ into the top-weight-zero hyperplane
$\{z \in V_{d + 1, N} \mid w_N(z)(d + 1) = 0\}$. -/
def cumulativeGridPointSnoc {d N : ℕ} (z : CumulativeGridPoint d N) :
    CumulativeGridPoint (d + 1) N :=
  ⟨Fin.snoc (α := fun _ ↦ ℤ) z.val (N : ℤ),
   fun a b hab ↦ by
     cases a using Fin.lastCases with
     | last => rw [← le_antisymm (Fin.le_last b) hab]
     | cast a' =>
       cases b using Fin.lastCases with
       | last => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (z.property.2 a').2
       | cast b' =>
         rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
         exact z.property.1 (Fin.castSucc_le_castSucc_iff.mp hab),
   fun r ↦ by
     cases r using Fin.lastCases with
     | last => rw [Fin.snoc_last]; exact ⟨Nat.cast_nonneg N, le_rfl⟩
     | cast r' => rw [Fin.snoc_castSucc]; exact z.property.2 r'⟩

/-- Underlying coordinate tuple of `cumulativeGridPointSnoc z`. -/
@[simp, grind =] theorem coe_cumulativeGridPointSnoc {d N : ℕ} (z : CumulativeGridPoint d N) :
    (cumulativeGridPointSnoc z).val = Fin.snoc (α := fun _ ↦ ℤ) z.val (N : ℤ) := rfl

/-- Projecting away the final coordinate maps `CumulativeGridPoint (d + 1) N` to
`CumulativeGridPoint d N`. -/
def cumulativeGridPointInit {d N : ℕ} (z : CumulativeGridPoint (d + 1) N) :
    CumulativeGridPoint d N :=
  ⟨Fin.init z.val, fun _ _ hab ↦ z.property.1 (Fin.castSucc_le_castSucc_iff.mpr hab),
   fun r ↦ z.property.2 r.castSucc⟩

/-- Underlying coordinate tuple of `cumulativeGridPointInit z`. -/
@[simp, grind =]
theorem coe_cumulativeGridPointInit {d N : ℕ} (z : CumulativeGridPoint (d + 1) N) :
    (cumulativeGridPointInit z).val = Fin.init z.val := rfl

/-- Projecting away the appended coordinate recovers the original cumulative grid point `z`. -/
@[simp] theorem cumulativeGridPointInit_snoc {d N : ℕ} (z : CumulativeGridPoint d N) :
    cumulativeGridPointInit (cumulativeGridPointSnoc z) = z := by
  ext r; simp [Fin.init, Fin.snoc_castSucc]

/-- `cumulativeGridPointSnoc` is injective. -/
theorem cumulativeGridPointSnoc_injective (d N : ℕ) :
    Function.Injective (cumulativeGridPointSnoc (d := d) (N := N)) :=
  Function.LeftInverse.injective cumulativeGridPointInit_snoc

/-- If $w_N(z)(d + 1) = 0$, then `cumulativeGridPointSnoc (cumulativeGridPointInit z) = z`. -/
theorem cumulativeGridPointSnoc_init_of_weight_last_eq_zero {d N : ℕ}
    {z : CumulativeGridPoint (d + 1) N}
    (hw : kuhnBarycentricWeight (d + 1) N z.val (Fin.last (d + 1)) = 0) :
    cumulativeGridPointSnoc (cumulativeGridPointInit z) = z := by
  rw [kuhnBarycentricWeight_succ_last] at hw
  ext r; cases r using Fin.lastCases with
  | last => simp only [coe_cumulativeGridPointSnoc, Fin.snoc_last]; omega
  | cast _ => simp [Fin.init, Fin.snoc_castSucc]

/-- On `i.castSucc` ($i \in \mathrm{Fin}(d + 1)$), `cumulativeGridPointSnoc z` preserves integer
barycentric weights. -/
theorem kuhnBarycentricWeight_cumulativeGridPointSnoc_castSucc {d N : ℕ}
    (z : CumulativeGridPoint d N) (i : Fin (d + 1)) :
    kuhnBarycentricWeight (d + 1) N (cumulativeGridPointSnoc z).val i.castSucc =
      kuhnBarycentricWeight d N z.val i := by
  have hext : ∀ p : Fin (d + 2),
      kuhnExtendedCoord (d + 1) N (cumulativeGridPointSnoc z).val p.castSucc =
        kuhnExtendedCoord d N z.val p := fun p ↦ by
    cases p using Fin.cases with
    | zero => simp
    | succ p' =>
      cases p' using Fin.lastCases with
      | last =>
        rw [Fin.castSucc_succ (Fin.last d), kuhnExtendedCoord_succ_castSucc, Fin.succ_last,
          kuhnExtendedCoord_last, coe_cumulativeGridPointSnoc, Fin.snoc_last]
      | cast r =>
        rw [Fin.castSucc_succ r.castSucc, kuhnExtendedCoord_succ_castSucc,
          kuhnExtendedCoord_succ_castSucc, coe_cumulativeGridPointSnoc, Fin.snoc_castSucc]
  rw [kuhnBarycentricWeight_def, kuhnBarycentricWeight_def, ← Fin.castSucc_succ, hext, hext]

/-- At `Fin.last (d + 1)`, `cumulativeGridPointSnoc z` has integer barycentric weight $0$. -/
theorem kuhnBarycentricWeight_cumulativeGridPointSnoc_last {d N : ℕ}
    (z : CumulativeGridPoint d N) :
    kuhnBarycentricWeight (d + 1) N (cumulativeGridPointSnoc z).val (Fin.last (d + 1)) = 0 := by
  rw [kuhnBarycentricWeight_succ_last, coe_cumulativeGridPointSnoc, Fin.snoc_last, sub_self]

private def kuhnTopPerm {d : ℕ} (π' : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases (Fin.last d) (fun j ↦ (π' j).castSucc)
  invFun := Fin.lastCases 0 (fun r ↦ (π'.symm r).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

private def kuhnTopBase {d N : ℕ} (b' : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.snoc (α := fun _ ↦ ℤ) b' ((N : ℤ) - 1)

private lemma kuhnVertex_kuhnTop_succ {d N : ℕ} (b' : Fin d → ℤ) (π' : Equiv.Perm (Fin d))
    (j : Fin (d + 1)) :
    kuhnVertex (kuhnTopBase (N := N) b') (kuhnTopPerm π') j.succ =
      Fin.snoc (α := fun _ ↦ ℤ) (kuhnVertex b' π' j) (N : ℤ) := by
  ext r; cases r using Fin.lastCases with
  | last => simp [kuhnVertex_apply, kuhnTopBase, kuhnTopPerm, Fin.snoc_last]
  | cast _ => simp [kuhnVertex_apply, kuhnTopBase, kuhnTopPerm, Fin.snoc_castSucc, Fin.val_succ]

private lemma isGridKuhnSimplex_kuhnTop {d N : ℕ} (hN : 1 ≤ N)
    {b' : Fin d → ℤ} {π' : Equiv.Perm (Fin d)} (hgrid : IsGridKuhnSimplex d N b' π') :
    IsGridKuhnSimplex (d + 1) N (kuhnTopBase (N := N) b') (kuhnTopPerm π') := fun k ↦ by
  cases k using Fin.cases with
  | zero =>
    rw [kuhnVertex_zero]
    have hb' : IsCumulativeGridPoint d N b' := by simpa using hgrid 0
    refine ⟨fun a c hac ↦ ?_, fun r ↦ ?_⟩
    · cases a using Fin.lastCases with
      | last => rw [← le_antisymm (Fin.le_last c) hac]
      | cast a' =>
        cases c using Fin.lastCases with
        | last =>
          simp only [kuhnTopBase, Fin.snoc_castSucc, Fin.snoc_last]
          have hlast := (hgrid (Fin.last d)).2 a'; simp only [kuhnVertex_last] at hlast; omega
        | cast c' =>
          simp only [kuhnTopBase, Fin.snoc_castSucc]
          exact hb'.1 (Fin.castSucc_le_castSucc_iff.mp hac)
    · cases r using Fin.lastCases with
      | last => simp only [kuhnTopBase, Fin.snoc_last]; omega
      | cast r' => simp only [kuhnTopBase, Fin.snoc_castSucc]; exact hb'.2 r'
  | succ j =>
    rw [kuhnVertex_kuhnTop_succ]; exact
        (cumulativeGridPointSnoc ⟨kuhnVertex b' π' j, hgrid j⟩).property

private def kuhnInitPerm {d : ℕ} (π : Equiv.Perm (Fin (d + 1))) (hπ0 : π 0 = Fin.last d) :
    Equiv.Perm (Fin d) where
  toFun j := ⟨(π j.succ : ℕ), Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π j.succ).isLt)
    (Fin.val_ne_of_ne fun hj ↦ Fin.succ_ne_zero j (π.injective (hj.trans hπ0.symm)))⟩
  invFun r := ⟨(π.symm r.castSucc : ℕ) - 1, by
    have hne : π.symm r.castSucc ≠ 0 := fun hr ↦
      Fin.castSucc_ne_last r (by rw [← hπ0, ← hr, π.apply_symm_apply])
    have := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hne)
    have := (π.symm r.castSucc).isLt; omega⟩
  left_inv j := by
    ext; dsimp only
    have hcast : (⟨(π j.succ : ℕ), Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π j.succ).isLt)
        (Fin.val_ne_of_ne fun hj ↦ Fin.succ_ne_zero j (π.injective (hj.trans hπ0.symm)))⟩ :
        Fin d).castSucc = π j.succ := rfl
    rw [hcast, π.symm_apply_apply]; simp
  right_inv r := by
    ext; dsimp only
    have hne : π.symm r.castSucc ≠ 0 := fun hr ↦
      Fin.castSucc_ne_last r (by rw [← hπ0, ← hr, π.apply_symm_apply])
    have hpos := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hne)
    have hsucc : (⟨(π.symm r.castSucc : ℕ) - 1, by
        have := (π.symm r.castSucc).isLt; omega⟩ : Fin d).succ = π.symm r.castSucc := by
      ext; simp; omega
    rw [hsucc, π.apply_symm_apply]; rfl

namespace PreAbstractSimplicialComplex

/-- Under `Finset.image cumulativeGridPointSnoc`, the $d$-simplices of $\mathcal{K}_{d, N}$
($1 \le N$) map to boundary $(d + 1)$-ridges of $\mathcal{K}_{d + 1, N}$, and conversely every
boundary $(d + 1)$-ridge in $\{z \in V_{d + 1, N} \mid w_N(z)(d + 1) = 0\}$ arises from one. -/
theorem isBoundaryRidge_image_snoc_iff {d N : ℕ} (hN : 1 ≤ N)
    {σ' : Finset (CumulativeGridPoint d N)} :
    (kuhnComplex (d + 1) N).IsBoundaryRidge (d + 1) (σ'.image cumulativeGridPointSnoc) ↔
      σ' ∈ kuhnComplex d N ∧ σ'.card = d + 1 := by
  have hinj := cumulativeGridPointSnoc_injective d N
  constructor
  · intro hb
    obtain ⟨hρK, hρcard⟩ := isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1
    have hcard_σ' : σ'.card = d + 1 := by simpa [Finset.card_image_of_injective _ hinj] using hρcard
    obtain ⟨τ, hτ, hρτ, hτcard⟩ := (isPure_kuhnComplex (d + 1) N).exists_coface hρK
    obtain ⟨b, π, hgrid, rfl⟩ := mem_kuhnComplex_and_card_eq_iff.mp ⟨hτ, hτcard⟩
    obtain ⟨k, hρ_eq⟩ := exists_erase_of_subset_gridKuhnSimplexFinset hgrid hρτ hρcard
    have hlast_N : ∀ j : Fin (d + 1), kuhnVertex b π (k.succAbove j) (Fin.last d) = (N : ℤ) := by
      intro j
      have hmem : gridKuhnVertex hgrid (k.succAbove j) ∈ σ'.image cumulativeGridPointSnoc := by
        rw [hρ_eq]
        exact Finset.mem_erase.mpr
          ⟨fun heq ↦ Fin.succAbove_ne k j (gridKuhnVertex_injective hgrid heq),
            mem_gridKuhnSimplexFinset_iff.mpr ⟨k.succAbove j, rfl⟩⟩
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
      simpa [Fin.snoc_last] using (congrFun (congrArg Subtype.val hw) (Fin.last d)).symm
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk_pos := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hk_ne)
      have hbN : b (Fin.last d) = (N : ℤ) := by
        simpa [Fin.succAbove_of_castSucc_lt k 0 (Fin.lt_def.mpr hk_pos)] using hlast_N 0
      have hvlast := (hgrid (Fin.last (d + 1))).2 (Fin.last d)
      simp only [kuhnVertex_last, hbN] at hvlast; omega
    subst hk0
    have hπ0 : π 0 = Fin.last d := by
      have hv1 := hlast_N 0; simp only [Fin.succAbove_zero] at hv1
      have hvlast := (hgrid (Fin.last (d + 1))).2 (Fin.last d)
      simp only [kuhnVertex_last] at hvlast
      by_contra hne
      have := Fin.val_ne_zero_iff.mpr fun h ↦ hne (by rw [← h, π.apply_symm_apply])
      simp only [kuhnVertex_apply, Fin.val_succ, Fin.val_zero] at hv1; split_ifs at hv1 <;> omega
    let π' := kuhnInitPerm π hπ0
    have hv_proj : ∀ j : Fin (d + 1),
        Fin.init (kuhnVertex b π j.succ) = kuhnVertex (Fin.init b) π' j := by
      intro j; ext r
      have hne : π.symm r.castSucc ≠ 0 := fun hr ↦
        Fin.castSucc_ne_last r (by rw [← hπ0, ← hr, π.apply_symm_apply])
      have := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hne)
      have hsymm_eq : (π'.symm r : ℕ) = (π.symm r.castSucc : ℕ) - 1 := rfl
      simp only [Fin.init, kuhnVertex_apply, hsymm_eq, Fin.val_succ]; split_ifs <;> omega
    have hgrid' : IsGridKuhnSimplex d N (Fin.init b) π' := fun j ↦ by
      rw [← hv_proj j]; exact
          (cumulativeGridPointInit ⟨kuhnVertex b π j.succ, hgrid j.succ⟩).property
    have hσ'_eq : σ' = gridKuhnSimplexFinset hgrid' := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
        (by rw [card_gridKuhnSimplexFinset, hcard_σ'])
      have hmem : cumulativeGridPointSnoc w ∈
          (gridKuhnSimplexFinset hgrid).erase (gridKuhnVertex hgrid 0) :=
        hρ_eq ▸ Finset.mem_image_of_mem _ hw
      obtain ⟨hne0, hmem_grid⟩ := Finset.mem_erase.mp hmem
      obtain ⟨m, hm⟩ := mem_gridKuhnSimplexFinset_iff.mp hmem_grid
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h : m = 0 ↦ hne0 (hm ▸ h ▸ rfl))
      have hinit : Fin.init (kuhnVertex b π j.succ) = w.val := by
        simpa [cumulativeGridPointInit_snoc] using
          congrArg (Subtype.val ∘ cumulativeGridPointInit) hm
      exact mem_gridKuhnSimplexFinset_iff.mpr
        ⟨j, Subtype.ext ((hv_proj j).symm.trans hinit)⟩
    exact ⟨hσ'_eq ▸ gridKuhnSimplexFinset_mem_kuhnComplex hgrid', hcard_σ'⟩
  · rintro ⟨hσ'K, hcard_σ'⟩
    obtain ⟨b', π', hgrid', rfl⟩ := mem_kuhnComplex_and_card_eq_iff.mp ⟨hσ'K, hcard_σ'⟩
    have hgrid := isGridKuhnSimplex_kuhnTop hN hgrid'
    let ρ := (gridKuhnSimplexFinset hgrid').image cumulativeGridPointSnoc
    have hρ_eq : ρ = (gridKuhnSimplexFinset hgrid).erase (gridKuhnVertex hgrid 0) := by
      ext z; simp only [ρ, Finset.mem_image, Finset.mem_erase, mem_gridKuhnSimplexFinset_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
        have heq_v :
            cumulativeGridPointSnoc (gridKuhnVertex hgrid' j) = gridKuhnVertex hgrid j.succ :=
          Subtype.ext (kuhnVertex_kuhnTop_succ b' π' j).symm
        rw [heq_v]
        exact ⟨fun h ↦ Fin.succ_ne_zero j (gridKuhnVertex_injective hgrid h), j.succ, rfl⟩
      · rintro ⟨hne0, m, rfl⟩
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h : m = 0 ↦ hne0 (h ▸ rfl))
        exact ⟨gridKuhnVertex hgrid' j, ⟨j, rfl⟩,
          Subtype.ext (kuhnVertex_kuhnTop_succ b' π' j).symm⟩
    have hρ_card : ρ.card = d + 1 := by simp [ρ, Finset.card_image_of_injective _ hinj]
    have hρ_ridge : (kuhnComplex (d + 1) N).IsRidge (d + 1) ρ :=
      isRidge_iff.mpr ⟨⟨(gridKuhnSimplexFinset_nonempty hgrid').image _, _, _, hgrid,
        hρ_eq ▸ Finset.erase_subset _ _⟩, hρ_card⟩
    rw [isBoundaryRidge_iff_ncard_of_finite (finite_faces_kuhnComplex (d + 1) N)]
    refine ⟨hρ_ridge, ?_⟩
    have hnot_p : ¬ IsGridKuhnSimplex (d + 1) N
        (kuhnPartner (kuhnTopBase (N := N) b') (kuhnTopPerm π') 0).1
        (kuhnPartner (kuhnTopBase (N := N) b') (kuhnTopPerm π') 0).2 := by
      intro hp
      have hv_last := (hp (Fin.last (d + 1))).2 (Fin.last d)
      have hp1 : (kuhnPartner (kuhnTopBase (N := N) b') (kuhnTopPerm π') 0).1 (Fin.last d) =
          (N : ℤ) := by
        have h2 : kuhnTopPerm π' 0 = Fin.last d := rfl
        rw [kuhnPartner_zero, h2]
        simp only [Pi.add_apply, Pi.single_eq_same, kuhnTopBase, Fin.snoc_last]; omega
      simp only [kuhnVertex_last, hp1] at hv_last; omega
    suffices hinc : (kuhnComplex (d + 1) N).incidentFacets (d + 1) ρ =
        {gridKuhnSimplexFinset hgrid} by rw [hinc, Set.ncard_singleton]
    ext τ; refine ⟨fun hτ ↦ ?_, ?_⟩
    · rcases incidentFacets_erase_subset_or_eq hgrid 0 hρ_card hρ_eq hτ with rfl | ⟨hp, _⟩
      · exact Set.mem_singleton _
      · exact (hnot_p hp).elim
    · rintro rfl
      exact mem_incidentFacets_iff.mpr ⟨gridKuhnSimplexFinset_mem_kuhnComplex hgrid,
        hρ_eq ▸ Finset.erase_subset _ _, card_gridKuhnSimplexFinset hgrid⟩

end PreAbstractSimplicialComplex

/-- Explicit bijection between the $d$-simplices of $\mathcal{K}_{d, N}$ and the boundary
$(d + 1)$-ridges of $\mathcal{K}_{d + 1, N}$ contained in the top-weight-zero hyperplane
$\{z \in V_{d + 1, N} \mid w_N(z)(d + 1) = 0\}$ ($1 \le N$), given by appending $N$ via
`cumulativeGridPointSnoc` with inverse `cumulativeGridPointInit`. -/
def kuhnTopBoundaryEquiv {d N : ℕ} (hN : 1 ≤ N) : {σ' : Finset (CumulativeGridPoint d N) //
      σ' ∈ PreAbstractSimplicialComplex.kuhnComplex d N ∧ σ'.card = d + 1} ≃
    {ρ : Finset (CumulativeGridPoint (d + 1) N) //
      (PreAbstractSimplicialComplex.kuhnComplex (d + 1) N).IsBoundaryRidge (d + 1) ρ ∧
        ∀ z ∈ ρ, kuhnBarycentricWeight (d + 1) N z.val (Fin.last (d + 1)) = 0} where
  toFun σ' := ⟨σ'.val.image cumulativeGridPointSnoc,
    (PreAbstractSimplicialComplex.isBoundaryRidge_image_snoc_iff hN).mpr σ'.property,
    fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      exact kuhnBarycentricWeight_cumulativeGridPointSnoc_last w⟩
  invFun ρ := ⟨ρ.val.image cumulativeGridPointInit, by
    have himg : (ρ.val.image cumulativeGridPointInit).image cumulativeGridPointSnoc = ρ.val := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun z hz ↦
        cumulativeGridPointSnoc_init_of_weight_last_eq_zero
            (ρ.property.2 z hz)).trans Finset.image_id
    have hb : (PreAbstractSimplicialComplex.kuhnComplex (d + 1) N).IsBoundaryRidge (d + 1)
        ((ρ.val.image cumulativeGridPointInit).image cumulativeGridPointSnoc) := by
      rw [himg]; exact ρ.property.1
    exact (PreAbstractSimplicialComplex.isBoundaryRidge_image_snoc_iff hN).mp hb⟩
  left_inv σ' := Subtype.ext (by
    dsimp only; rw [Finset.image_image]
    exact (Finset.image_congr fun _ _ ↦ cumulativeGridPointInit_snoc _).trans Finset.image_id)
  right_inv ρ := Subtype.ext (by
    dsimp only; rw [Finset.image_image]; exact (Finset.image_congr fun z hz ↦
      cumulativeGridPointSnoc_init_of_weight_last_eq_zero
          (ρ.property.2 z hz)).trans Finset.image_id)

/-- Forward evaluation of `kuhnTopBoundaryEquiv`: images a $d$-simplex under
`cumulativeGridPointSnoc`. -/
@[simp, grind =] theorem coe_kuhnTopBoundaryEquiv_apply {d N : ℕ} (hN : 1 ≤ N)
    (σ' : {σ' : Finset (CumulativeGridPoint d N) //
      σ' ∈ PreAbstractSimplicialComplex.kuhnComplex d N ∧ σ'.card = d + 1}) :
    (kuhnTopBoundaryEquiv hN σ').val = σ'.val.image cumulativeGridPointSnoc := rfl

/-- Inverse evaluation of `kuhnTopBoundaryEquiv`: images a top-face boundary ridge under
`cumulativeGridPointInit`. -/
@[simp, grind =] theorem coe_kuhnTopBoundaryEquiv_symm_apply {d N : ℕ} (hN : 1 ≤ N)
    (ρ : {ρ : Finset (CumulativeGridPoint (d + 1) N) //
      (PreAbstractSimplicialComplex.kuhnComplex (d + 1) N).IsBoundaryRidge (d + 1) ρ ∧
        ∀ z ∈ ρ, kuhnBarycentricWeight (d + 1) N z.val (Fin.last (d + 1)) = 0}) :
    ((kuhnTopBoundaryEquiv hN).symm ρ).val = ρ.val.image cumulativeGridPointInit := rfl

end TopBoundaryBijection
