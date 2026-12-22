module

public import PaperLib.GroupTheory.Nilpotent.Engel
public import PaperLib.GroupTheory.Nilpotent.HirschLength
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent

/-!
# Gruenberg's Theorem on Solvable Engel Groups and Periodic Torsion Finiteness

This module completes the Engel/locally-nilpotent bridge, proves Gruenberg's theorem (1953) on
solvable Engel groups together with the infinite dihedral separation witness, and establishes
finiteness of the periodic torsion subgroup and quotient invariance of Hirsch length for finitely
generated nilpotent groups:

1. **Local-nilpotency / Engel bridge**:
   Pullback of `Group.IsLocallyNilpotent` along injective monoid homomorphisms
   (`Group.IsLocallyNilpotent.of_injective`) and the implication from local nilpotency to the Engel
   condition (`Group.instIsEngelOfIsLocallyNilpotent`).
2. **Gruenberg's theorem on solvable Engel groups (1953)**:
   Every finitely generated solvable Engel group is nilpotent
   (`Group.isNilpotent_of_fg_of_isSolvable_of_isEngel`) and hence polycyclic
   (`Group.isPolycyclic_of_fg_of_isSolvable_of_isEngel`), characterizing nilpotency among finitely
   generated groups as solvability plus the Engel condition
   (`Group.isNilpotent_iff_isSolvable_and_isEngel_of_fg`). Consequently, every solvable Engel group
   is locally nilpotent (`Group.isLocallyNilpotent_of_isSolvable_of_isEngel`,
   `Group.isLocallyNilpotent_iff_isSolvable_and_isEngel_of_isSolvable`). By contrast,
   `DihedralGroup 0` has derived length at most `2` (`DihedralGroup.derivedSeries_two_zero`) yet
   satisfies $[r_i, {}_k s_j] = r_{2^k i}$ (`DihedralGroup.engelCommutator_r_sr_zero`), so it is
   neither Engel (`DihedralGroup.not_isEngel_zero`) nor locally nilpotent
   (`DihedralGroup.not_isLocallyNilpotent_zero`).
3. **Finiteness of periodic torsion and Hirsch length quotient invariance**:
   For any finitely generated nilpotent group `G`, `Group.periodicTorsion G` is finite
   (`Group.instFinitePeriodicTorsionOfFGOfIsNilpotent`) with Hirsch length `0`
   (`Group.hirschLength_periodicTorsion_eq_zero`), `G ⧸ Group.periodicTorsion G` preserves the
   Hirsch length of `G` (`Group.hirschLength_quotient_periodicTorsion`), and for any locally
   nilpotent group `G` and `n > 0`, `x ↦ x ^ n` is injective on `G ⧸ Group.periodicTorsion G`
   (`Group.pow_injective_quotient_periodicTorsion`).

## Main declarations

* `Group.IsLocallyNilpotent.of_injective`, `Group.instIsEngelOfIsLocallyNilpotent`.
* `Group.isNilpotent_of_fg_of_isSolvable_of_isEngel`,
  `Group.isPolycyclic_of_fg_of_isSolvable_of_isEngel`,
  `Group.isNilpotent_iff_isSolvable_and_isEngel_of_fg`,
  `Group.isLocallyNilpotent_of_isSolvable_of_isEngel`,
  `Group.isLocallyNilpotent_iff_isSolvable_and_isEngel_of_isSolvable`.
* `DihedralGroup.derivedSeries_two_zero`, `DihedralGroup.engelCommutator_r_sr_zero`,
  `DihedralGroup.not_isEngel_zero`, `DihedralGroup.not_isLocallyNilpotent_zero`,
  `DihedralGroup.fg_isSolvable_and_not_isEngel_and_not_isLocallyNilpotent_zero`.
* `Group.instFinitePeriodicTorsionOfFGOfIsNilpotent`,
  `Group.hirschLength_periodicTorsion_eq_zero`,
  `Group.hirschLength_quotient_periodicTorsion`,
  `Group.pow_injective_quotient_periodicTorsion`.
-/

public section

open scoped commutatorElement

/-! ### 1. Local-Nilpotency / Engel Permanence Bridge -/

namespace Group

/-- Local nilpotency pulls back along injective group homomorphisms. -/
theorem IsLocallyNilpotent.of_injective {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] [IsLocallyNilpotent H] {f : F} (hf : Function.Injective f) :
    IsLocallyNilpotent G where
  isNilpotent_closure s hs := by
    let φ : G →* H := f
    have : IsNilpotent ↥((Subgroup.closure s).map φ) :=
      (MonoidHom.map_closure φ s) ▸ IsLocallyNilpotent.isNilpotent_closure _ (hs.image φ)
    exact nilpotent_of_mulEquiv (Subgroup.equivMapOfInjective (Subgroup.closure s) φ hf).symm

/-- Every locally nilpotent group is an Engel group: any pair of elements generates a nilpotent
subgroup in which left-normed Engel commutators eventually vanish. -/
instance instIsEngelOfIsLocallyNilpotent {G : Type*} [Group G] [IsLocallyNilpotent G] :
    IsEngel G where
  exists_engelCommutator_eq_one x y := by
    let K := Subgroup.closure ({x, y} : Set G)
    have : IsNilpotent K :=
      IsLocallyNilpotent.isNilpotent_closure _ ((Set.finite_singleton y).insert x)
    let xK : K := ⟨x, Subgroup.subset_closure (by simp)⟩
    let yK : K := ⟨y, Subgroup.subset_closure (by simp)⟩
    obtain ⟨k, hk⟩ := isEngel_iff.mp (inferInstance : IsEngel K) xK yK
    have hmap := congrArg K.subtype hk
    rw [map_engelCommutator, map_one] at hmap
    exact ⟨k, hmap⟩

end Group

/-! ### 2. Gruenberg's Theorem on Solvable Engel Groups (1953) -/

section GruenbergTheorem

universe u

private def dispHom {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B] (l : L) :
    B →* B where
  toFun b := b * (l • b)⁻¹
  map_one' := by simp
  map_mul' b₁ b₂ := by
    rw [smul_mul', mul_inv_rev, mul_comm (l • b₂)⁻¹ (l • b₁)⁻¹]
    exact mul_mul_mul_comm b₁ b₂ (l • b₁)⁻¹ (l • b₂)⁻¹

private lemma dispHom_one {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B]
    (b : B) : dispHom (1 : L) b = 1 := by
  change b * ((1 : L) • b)⁻¹ = 1
  rw [one_smul, mul_inv_cancel]

private lemma dispHom_mul_left {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B]
    (l₁ l₂ : L) (b : B) : dispHom (l₁ * l₂) b = dispHom l₁ b * l₁ • dispHom l₂ b := by
  change b * ((l₁ * l₂) • b)⁻¹ = (b * (l₁ • b)⁻¹) * l₁ • (b * (l₂ • b)⁻¹)
  rw [mul_smul, smul_mul', smul_inv', mul_assoc, inv_mul_cancel_left]

private lemma dispHom_inv_left {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B]
    (l : L) (b : B) : dispHom l⁻¹ b = (l⁻¹ • dispHom l b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← dispHom_mul_left, inv_mul_cancel, dispHom_one])

private lemma smul_eq_inv_dispHom_mul {L B : Type*} [Group L] [CommGroup B]
    [MulDistribMulAction L B] (l : L) (b : B) : l • b = (dispHom l b)⁻¹ * b := by
  change l • b = (b * (l • b)⁻¹)⁻¹ * b
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

private def iterDisp {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B] (l : L) :
    ℕ → B → B
  | 0, b => b
  | k + 1, b => dispHom l (iterDisp l k b)

private lemma iterDisp_succ_right {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B]
    (l : L) : ∀ (k : ℕ) (b : B), iterDisp l (k + 1) b = iterDisp l k (dispHom l b)
  | 0, _ => rfl
  | k + 1, b => congrArg (dispHom l) (iterDisp_succ_right l k b)

private def IsLocallyUnipotent (L B : Type*) [Group L] [CommGroup B]
    [MulDistribMulAction L B] : Prop :=
  ∀ (l : L) (b : B), ∃ k : ℕ, iterDisp l k b = 1

private def relUCS (L B : Type*) [Group L] [CommGroup B] [MulDistribMulAction L B] :
    ℕ → Subgroup B
  | 0 => ⊥
  | m + 1 => ⨅ l : L, (relUCS L B m).comap (dispHom l)

private lemma mem_relUCS_succ {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B]
    {m : ℕ} {b : B} : b ∈ relUCS L B (m + 1) ↔ ∀ l : L, dispHom l b ∈ relUCS L B m := by
  rw [relUCS, Subgroup.mem_iInf]; rfl

private lemma relUCS_mono (L B : Type*) [Group L] [CommGroup B] [MulDistribMulAction L B] :
    Monotone (relUCS L B) :=
  monotone_nat_of_le_succ fun m ↦ by
    induction m with
    | zero => exact bot_le
    | succ _ ih => exact fun _ hb ↦ mem_relUCS_succ.mpr fun l ↦ ih (mem_relUCS_succ.mp hb l)

private lemma smul_mem_relUCS {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B] :
    ∀ {m : ℕ} (l : L) {b : B}, b ∈ relUCS L B m → l • b ∈ relUCS L B m
  | 0, l, b, hb => by rw [relUCS, Subgroup.mem_bot] at hb ⊢; rw [hb, smul_one]
  | m + 1, l, b, hb => by
    rw [smul_eq_inv_dispHom_mul]
    exact mul_mem (inv_mem (relUCS_mono L B (Nat.le_succ m) (mem_relUCS_succ.mp hb l))) hb

private lemma smul_mem_relUCS_normal {L B : Type*} [Group L] [CommGroup B]
    [MulDistribMulAction L B] (H : Subgroup L) [hN : H.Normal] :
    ∀ {m : ℕ} (g : L) {b : B}, b ∈ relUCS ↥H B m → g • b ∈ relUCS ↥H B m
  | 0, g, b, hb => by rw [relUCS, Subgroup.mem_bot] at hb ⊢; rw [hb, smul_one]
  | m + 1, g, b, hb =>
    mem_relUCS_succ.mpr fun h ↦ by
      let h' : ↥H := ⟨g⁻¹ * h.val * g, by simpa using hN.conj_mem h.val h.property g⁻¹⟩
      have heq : dispHom h (g • b) = g • dispHom h' b := by
        change g • b * (h.val • (g • b))⁻¹ = g • (b * ((g⁻¹ * h.val * g) • b)⁻¹)
        rw [smul_mul', smul_inv', ← mul_smul, ← mul_smul,
          show g * (g⁻¹ * h.val * g) = h.val * g by group]
      exact heq ▸ smul_mem_relUCS_normal H g (mem_relUCS_succ.mp hb h')

private def dispStab {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B]
    (M : Subgroup B) (hM : ∀ (l : L) {x : B}, x ∈ M → l • x ∈ M) (b : B) : Subgroup L where
  carrier := {l : L | dispHom l b ∈ M}
  one_mem' := by change dispHom 1 b ∈ M; rw [dispHom_one]; exact one_mem M
  mul_mem' {l₁ l₂} h₁ h₂ := by
    change dispHom (l₁ * l₂) b ∈ M; rw [dispHom_mul_left]; exact mul_mem h₁ (hM l₁ h₂)
  inv_mem' {l} hl := by
    change dispHom l⁻¹ b ∈ M; rw [dispHom_inv_left]; exact inv_mem (hM l⁻¹ hl)

@[instance_reducible]
private def quotientMulDistribMulAction {L B : Type*} [Group L] [CommGroup B]
    [MulDistribMulAction L B] (M : Subgroup B) (hM : ∀ (l : L) {x : B}, x ∈ M → l • x ∈ M) :
    MulDistribMulAction L (B ⧸ M) where
  smul l := QuotientGroup.map M M (MulDistribMulAction.toMonoidHom B l) fun _ hx ↦ hM l hx
  one_smul q := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (QuotientGroup.mk' M) (one_smul L b)
  mul_smul l₁ l₂ q := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (QuotientGroup.mk' M) (mul_smul l₁ l₂ b)
  smul_mul l q₁ q₂ := map_mul _ q₁ q₂
  smul_one l := map_one _

private lemma mem_relUCS_of_fixed_of_iterDisp_eq_one {L B : Type*} [Group L] [CommGroup B]
    [MulDistribMulAction L B] {H : Subgroup L} [hN : H.Normal] {t : L}
    (htop : H ⊔ Subgroup.zpowers t = ⊤) :
    ∀ {k : ℕ} {b : B}, (∀ h ∈ H, h • b = b) → iterDisp t k b = 1 → b ∈ relUCS L B k
  | 0, b, _, hk => by rw [relUCS, Subgroup.mem_bot]; exact hk
  | k + 1, b, hfix, hk => by
    have hfix_disp : ∀ h ∈ H, h • dispHom t b = dispHom t b := fun h hh ↦ by
      change h • (b * (t • b)⁻¹) = b * (t • b)⁻¹
      have hconj : t⁻¹ * h * t ∈ H := by simpa using hN.conj_mem h hh t⁻¹
      rw [smul_mul', smul_inv', hfix h hh, ← mul_smul,
        show h * t = t * (t⁻¹ * h * t) by group, mul_smul, hfix _ hconj]
    have ht_mem : dispHom t b ∈ relUCS L B k :=
      mem_relUCS_of_fixed_of_iterDisp_eq_one htop hfix_disp (iterDisp_succ_right t k b ▸ hk)
    have hle : (⊤ : Subgroup L) ≤ dispStab (relUCS L B k) smul_mem_relUCS b := by
      rw [← htop]
      refine sup_le (fun h hh ↦ ?_) (Subgroup.zpowers_le.mpr ht_mem)
      change b * (h • b)⁻¹ ∈ relUCS L B k; rw [hfix h hh, mul_inv_cancel]; exact one_mem _
    exact mem_relUCS_succ.mpr fun l ↦ hle (Subgroup.mem_top l)

private def wordDisp {L B : Type*} [Group L] [CommGroup B] [MulDistribMulAction L B] :
    ∀ {k : ℕ}, (Fin k → L) → B → B
  | 0, _, b => b
  | _ + 1, w, b => wordDisp (Fin.tail w) (dispHom (w 0) b)

private lemma wordDisp_mem_of_mk_mem_relUCS {L B : Type*} [Group L] [CommGroup B]
    [MulDistribMulAction L B] (M : Subgroup B) (hM : ∀ (l : L) {x : B}, x ∈ M → l • x ∈ M) :
    let actQ : MulDistribMulAction L (B ⧸ M) := quotientMulDistribMulAction M hM
    ∀ (k : ℕ) {x : B}, QuotientGroup.mk' M x ∈ @relUCS L (B ⧸ M) _ _ actQ k →
      ∀ w : Fin k → L, wordDisp w x ∈ M := by
  intro actQ
  have hmk_disp : ∀ (l : L) (x : B),
      QuotientGroup.mk' M (dispHom l x) =
        @dispHom L (B ⧸ M) _ _ actQ l (QuotientGroup.mk' M x) := fun l x ↦ by
    change QuotientGroup.mk' M (x * (l • x)⁻¹) =
      QuotientGroup.mk' M x * (QuotientGroup.mk' M (l • x))⁻¹
    rw [map_mul, map_inv]
  intro k
  induction k with
  | zero =>
    intro x hx _
    rwa [relUCS, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
  | succ k ih =>
    intro x hx w
    refine ih ?_ (Fin.tail w)
    rw [hmk_disp]
    exact @mem_relUCS_succ L (B ⧸ M) _ _ actQ _ _ |>.mp hx (w 0)

private lemma mem_relUCS_of_forall_wordDisp_mem {L B : Type*} [Group L] [CommGroup B]
    [MulDistribMulAction L B] {S : Finset L} (hS : Subgroup.closure (S : Set L) = ⊤) {N : ℕ} :
    ∀ (k : ℕ) {x : B},
      (∀ w : Fin k → ↥S, wordDisp (fun i ↦ (w i).val) x ∈ relUCS L B N) →
      x ∈ relUCS L B (k + N)
  | 0, x, hw => by rw [Nat.zero_add]; exact hw Fin.elim0
  | k + 1, x, hw => by
    rw [Nat.succ_add]
    have hle : (⊤ : Subgroup L) ≤ dispStab (relUCS L B (k + N)) smul_mem_relUCS x := by
      rw [← hS, Subgroup.closure_le]
      intro s hs
      refine mem_relUCS_of_forall_wordDisp_mem hS k fun w' ↦ ?_
      let w : Fin (k + 1) → ↥S := Fin.cons ⟨s, Finset.mem_coe.mp hs⟩ w'
      have htail : Fin.tail (fun i : Fin (k + 1) ↦ (w i).val) = fun i : Fin k ↦ (w' i).val :=
        funext fun i ↦ by simp [w, Fin.tail]
      simpa only [wordDisp, w, Fin.cons_zero, htail] using hw w
    exact mem_relUCS_succ.mpr fun l ↦ hle (Subgroup.mem_top l)

private def UnipotentHypercentral (L : Type u) [Group L] : Prop :=
  ∀ (B : Type u) [CommGroup B] [MulDistribMulAction L B],
    IsLocallyUnipotent L B → ∀ b : B, ∃ m : ℕ, b ∈ relUCS L B m

private lemma unipotentHypercentral_of_subsingleton {L : Type u} [Group L] [Subsingleton L] :
    UnipotentHypercentral L := fun _ _ _ _ b ↦
  ⟨1, mem_relUCS_succ.mpr fun l ↦ by
    rw [Subsingleton.elim l 1, dispHom_one, relUCS]; exact one_mem ⊥⟩

private lemma unipotentHypercentral_of_mulEquiv {L₁ L₂ : Type u} [Group L₁] [Group L₂]
    (e : L₁ ≃* L₂) (h₁ : UnipotentHypercentral L₁) : UnipotentHypercentral L₂ := by
  intro B _ _ hLU₂ b
  let act₁ : MulDistribMulAction L₁ B := MulDistribMulAction.compHom B e.toMonoidHom
  have hdisp : ∀ (l₁ : L₁) (x : B),
      @dispHom L₁ B _ _ act₁ l₁ x = dispHom (e l₁) x := fun _ _ ↦ rfl
  have hiter : ∀ (l₁ : L₁) (k : ℕ) (x : B),
      @iterDisp L₁ B _ _ act₁ l₁ k x = iterDisp (e l₁) k x := fun l₁ k ↦ by
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ _ ih => exact fun x ↦ by simp only [iterDisp, ih, hdisp]
  have hLU₁ : @IsLocallyUnipotent L₁ B _ _ act₁ := fun l₁ x ↦
    let ⟨k, hk⟩ := hLU₂ (e l₁) x; ⟨k, (hiter l₁ k x).trans hk⟩
  have hrel : ∀ m : ℕ, @relUCS L₁ B _ _ act₁ m = relUCS L₂ B m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ _ ih =>
      ext x
      rw [@mem_relUCS_succ L₁ B _ _ act₁, mem_relUCS_succ]
      simp only [hdisp, ih]
      exact ⟨fun h l₂ ↦ e.apply_symm_apply l₂ ▸ h (e.symm l₂), fun h l₁ ↦ h (e l₁)⟩
  obtain ⟨m, hm⟩ := @h₁ B _ act₁ hLU₁ b
  exact ⟨m, hrel m ▸ hm⟩

private lemma unipotentHypercentral_of_normal_of_isCyclic {L : Type u} [Group L] [Group.FG L]
    (H : Subgroup L) [H.Normal] [IsCyclic (L ⧸ H)] (hH : UnipotentHypercentral ↥H) :
    UnipotentHypercentral L := by
  classical
  obtain ⟨qbar, hqbar⟩ := IsCyclic.exists_generator (α := L ⧸ H)
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective qbar
  have htop : H ⊔ Subgroup.zpowers t = ⊤ := eq_top_iff.mpr fun l _ ↦ by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hqbar (QuotientGroup.mk' H l))
    rw [← ht] at hz
    change QuotientGroup.mk' H t ^ z = QuotientGroup.mk' H l at hz
    rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hz
    simpa only [mul_inv_cancel_left] using mul_mem
      (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers t z)) (Subgroup.mem_sup_left hz)
  obtain ⟨Sset, hSgen, hSfin⟩ := Group.fg_iff.mp ‹Group.FG L›
  let S : Finset L := hSfin.toFinset
  have hS : Subgroup.closure (S : Set L) = ⊤ := by rwa [hSfin.coe_toFinset]
  intro B _ _ hLU b
  have hiterH : ∀ (h : ↥H) (n : ℕ) (y : B), iterDisp h n y = iterDisp h.val n y := fun h n ↦ by
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ _ ihn => exact fun y ↦ by simp only [iterDisp, ihn]; rfl
  have hLU_H : IsLocallyUnipotent ↥H B := fun h x ↦
    let ⟨n, hn⟩ := hLU h.val x; ⟨n, (hiterH h n x).trans hn⟩
  obtain ⟨m₀, hm₀⟩ := hH B hLU_H b
  suffices ∀ (m : ℕ) (x : B), x ∈ relUCS ↥H B m → ∃ N : ℕ, x ∈ relUCS L B N from this m₀ b hm₀
  intro m
  induction m with
  | zero => intro x hx; rw [relUCS, Subgroup.mem_bot] at hx; exact ⟨0, hx ▸ one_mem _⟩
  | succ m ih =>
    intro x hx
    set M := relUCS ↥H B m
    have hM_inv : ∀ (l : L) {y : B}, y ∈ M → l • y ∈ M := smul_mem_relUCS_normal H
    let actQ : MulDistribMulAction L (B ⧸ M) := quotientMulDistribMulAction M hM_inv
    have hfix : ∀ h ∈ H, @SMul.smul L (B ⧸ M) actQ.toSMul h (QuotientGroup.mk' M x) =
        QuotientGroup.mk' M x := fun h hh ↦ by
      change QuotientGroup.mk' M (h • x) = QuotientGroup.mk' M x
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, mul_comm]
      exact mem_relUCS_succ.mp hx ⟨h, hh⟩
    obtain ⟨k, hk⟩ := hLU t x
    have hk_quot : @iterDisp L (B ⧸ M) _ _ actQ t k (QuotientGroup.mk' M x) = 1 := by
      have hmap_iter : ∀ (n : ℕ) (y : B),
          @iterDisp L (B ⧸ M) _ _ actQ t n (QuotientGroup.mk' M y) =
            QuotientGroup.mk' M (iterDisp t n y) := fun n ↦ by
        induction n with
        | zero => exact fun _ ↦ rfl
        | succ n ihn =>
          intro y
          change @dispHom L (B ⧸ M) _ _ actQ t
              (@iterDisp L (B ⧸ M) _ _ actQ t n (QuotientGroup.mk' M y)) =
            QuotientGroup.mk' M (dispHom t (iterDisp t n y))
          rw [ihn]
          change QuotientGroup.mk' M (iterDisp t n y) *
              (QuotientGroup.mk' M (t • iterDisp t n y))⁻¹ =
            QuotientGroup.mk' M (iterDisp t n y * (t • iterDisp t n y)⁻¹)
          rw [map_mul, map_inv]
      rw [hmap_iter, hk, map_one]
    have hx_quot : QuotientGroup.mk' M x ∈ @relUCS L (B ⧸ M) _ _ actQ k :=
      @mem_relUCS_of_fixed_of_iterDisp_eq_one L (B ⧸ M) _ _ actQ H _ t htop k _ hfix hk_quot
    have hwords : ∀ w : Fin k → ↥S, wordDisp (fun i ↦ (w i).val) x ∈ M := fun w ↦
      wordDisp_mem_of_mk_mem_relUCS M hM_inv k hx_quot (fun i ↦ (w i).val)
    choose N hN using fun w : Fin k → ↥S ↦ ih (wordDisp (fun i ↦ (w i).val) x) (hwords w)
    exact ⟨k + (Finset.univ : Finset (Fin k → ↥S)).sup N,
      mem_relUCS_of_forall_wordDisp_mem hS k fun w ↦
        relUCS_mono L B (Finset.le_sup (Finset.mem_univ w)) (hN w)⟩

private lemma unipotentHypercentral_of_isPolycyclic {Q : Type u} [Group Q] [Group.IsPolycyclic Q] :
    UnipotentHypercentral Q := by
  obtain ⟨r, S, hS⟩ := Group.isPolycyclic_iff.mp ‹Group.IsPolycyclic Q›
  have hstep : ∀ j : Fin (r + 1), UnipotentHypercentral ↥(S j) := fun j ↦
    Fin.induction
      (by
        have : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr hS.bot_eq).toEquiv.subsingleton
        exact unipotentHypercentral_of_subsingleton)
      (fun i ih ↦ by
        let K : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
        have : K.Normal := hS.normal_subgroupOf i
        have : IsCyclic (↥(S i.succ) ⧸ K) := hS.isCyclic_quotient i
        exact unipotentHypercentral_of_normal_of_isCyclic K <|
          unipotentHypercentral_of_mulEquiv
            (Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i)).symm ih)
      j
  exact unipotentHypercentral_of_mulEquiv
    ((MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv) (hstep (Fin.last r))

private lemma exists_finset_normalClosure_ge_lcs {G : Type*} [Group G] {X : Finset G}
    (hX : Subgroup.closure (X : Set G) = ⊤) :
    ∀ c : ℕ, ∃ F : Finset G, (F : Set G) ⊆ (⊤ : Subgroup G).lowerCentralSeries c ∧
      (⊤ : Subgroup G).lowerCentralSeries c ≤ Subgroup.normalClosure (F : Set G)
  | 0 =>
    ⟨X, fun x _ ↦ Subgroup.lowerCentralSeries_zero (⊤ : Subgroup G) ▸ Subgroup.mem_top x,
      by rw [Subgroup.lowerCentralSeries_zero, ← hX, Subgroup.closure_le]
         exact Subgroup.subset_normalClosure⟩
  | c + 1 => by
    classical
    obtain ⟨F, hF_sub, hF_le⟩ := exists_finset_normalClosure_ge_lcs hX c
    let F' : Finset G := F.biUnion fun w ↦ X.image fun x ↦ ⁅w, x⁆
    refine ⟨F', ?_, ?_⟩
    · intro z hz
      simp only [F', Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at hz
      obtain ⟨w, hw, x, _, rfl⟩ := hz
      exact Subgroup.commutator_mem_commutator (hF_sub hw) (Subgroup.mem_top x)
    · set N := Subgroup.normalClosure (F' : Set G)
      let ν := QuotientGroup.mk' N
      let C := (Subgroup.center (G ⧸ N)).comap ν
      have hF_C : (F : Set G) ⊆ C := fun w hw ↦ by
        have hw' : w ∈ F := Finset.mem_coe.mp hw
        have hcent_top :
            (⊤ : Subgroup G) ≤ (Subgroup.centralizer ({ν w} : Set (G ⧸ N))).comap ν := by
          rw [← hX, Subgroup.closure_le]
          intro x hx
          have hx' : x ∈ X := Finset.mem_coe.mp hx
          change ν x ∈ Subgroup.centralizer ({ν w} : Set (G ⧸ N))
          rw [Subgroup.mem_centralizer_iff]
          rintro _ rfl
          have hmem : ⁅w, x⁆ ∈ N := Subgroup.subset_normalClosure <| by
            simp only [F', Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
            exact ⟨w, hw', x, hx', rfl⟩
          exact commutatorElement_eq_one_iff_mul_comm.mp
            ((map_commutatorElement ν w x).symm.trans ((QuotientGroup.eq_one_iff ⁅w, x⁆).mpr hmem))
        change ν w ∈ Subgroup.center (G ⧸ N)
        rw [Subgroup.mem_center_iff]
        intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact (Subgroup.mem_centralizer_iff.mp (hcent_top (Subgroup.mem_top g)) (ν w) rfl).symm
      have hlcs_C : (⊤ : Subgroup G).lowerCentralSeries c ≤ C :=
        hF_le.trans (Subgroup.normalClosure_le_normal hF_C)
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro u hu g _
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (hlcs_C hu) (ν g)).symm

private lemma lcs_le_ucs_add {G : Type*} [Group G] {M : ℕ} :
    ∀ (t k : ℕ), (⊤ : Subgroup G).lowerCentralSeries (k + t) ≤ Subgroup.upperCentralSeries G M →
      (⊤ : Subgroup G).lowerCentralSeries k ≤ Subgroup.upperCentralSeries G (M + t)
  | 0, _, h => by simpa only [Nat.add_zero] using h
  | t + 1, k, h => by
    have ih := lcs_le_ucs_add t (k + 1) (by rwa [Nat.add_right_comm k 1 t])
    exact fun _ hx ↦ (Nat.add_succ M t).symm ▸ Subgroup.mem_upperCentralSeries_succ_iff.mpr
      fun g ↦ ih (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g))

private lemma isNilpotent_of_derivedSeries_eq_bot :
    ∀ (d : ℕ) {G : Type u} [Group G] [Group.FG G] [Group.IsEngel G],
      Subgroup.derivedSeries G d = ⊥ → Group.IsNilpotent G
  | 0, G, _, _, _, hd => by
    rw [Subgroup.derivedSeries_zero] at hd
    have : Subsingleton G := ⟨fun x y ↦
      (Subgroup.mem_bot.mp (hd ▸ Subgroup.mem_top x)).trans
        (Subgroup.mem_bot.mp (hd ▸ Subgroup.mem_top y)).symm⟩
    infer_instance
  | d + 1, G, _, _, _, hd1 => by
    classical
    set A := Subgroup.derivedSeries G d
    let commA : CommGroup ↥A :=
      { (inferInstance : Group ↥A) with
        mul_comm := fun x y ↦ Subtype.ext <| commutatorElement_eq_one_iff_mul_comm.mp <|
          Subgroup.mem_bot.mp (hd1 ▸ Subgroup.commutator_mem_commutator x.property y.property) }
    let π := QuotientGroup.mk' A
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective A
    have hdQ : Subgroup.derivedSeries (G ⧸ A) d = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq hπ_surj d]
      exact (Subgroup.map_eq_bot_iff A).mpr (QuotientGroup.ker_mk' A).ge
    have hQ_nil : Group.IsNilpotent (G ⧸ A) := isNilpotent_of_derivedSeries_eq_bot d hdQ
    have hQ_poly : Group.IsPolycyclic (G ⧸ A) := Group.IsPolycyclic.of_fg_isNilpotent
    have hQ_uh : UnipotentHypercentral (G ⧸ A) := unipotentHypercentral_of_isPolycyclic
    let ρ : (G ⧸ A) →* MulAut ↥A :=
      QuotientGroup.lift A (MulAut.conjNormal (H := A)) fun g hg ↦ by
        ext a; change g * a.val * g⁻¹ = a.val
        have hcomm : g * a.val = a.val * g :=
          congrArg Subtype.val (@mul_comm ↥A commA.toCommMagma ⟨g, hg⟩ a)
        rw [hcomm, mul_inv_cancel_right]
    let actQA : MulDistribMulAction (G ⧸ A) ↥A := MulDistribMulAction.compHom ↥A ρ
    have hdisp_val : ∀ (g : G) (a : ↥A),
        (@dispHom (G ⧸ A) ↥A _ commA actQA (π g) a).val = ⁅a.val, g⁆ := fun g a ↦ by
      change a.val * (g * a.val * g⁻¹)⁻¹ = ⁅a.val, g⁆; rw [commutatorElement_def]; group
    have hiter_val : ∀ (g : G) (k : ℕ) (a : ↥A),
        (@iterDisp (G ⧸ A) ↥A _ commA actQA (π g) k a).val = engelCommutator a.val g k :=
            fun g k ↦ by
      induction k with
      | zero => exact fun _ ↦ rfl
      | succ k ihk =>
        intro a
        change (@dispHom (G ⧸ A) ↥A _ commA actQA (π g)
            (@iterDisp (G ⧸ A) ↥A _ commA actQA (π g) k a)).val = _
        rw [hdisp_val, ihk, engelCommutator_succ]
    have hLU_QA : @IsLocallyUnipotent (G ⧸ A) ↥A _ commA actQA := fun q a ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := Group.isEngel_iff.mp ‹Group.IsEngel G› a.val g
      exact ⟨k, Subtype.ext ((hiter_val g k a).trans hk)⟩
    have hrel_le_ucs : ∀ (m : ℕ) (a : ↥A),
        a ∈ @relUCS (G ⧸ A) ↥A _ commA actQA m →
          a.val ∈ Subgroup.upperCentralSeries G m := fun m ↦ by
      induction m with
      | zero =>
        intro a ha; rw [relUCS, Subgroup.mem_bot] at ha; rw [ha, OneMemClass.coe_one]
        exact one_mem _
      | succ m ihm =>
        exact fun a ha ↦ Subgroup.mem_upperCentralSeries_succ_iff.mpr fun g ↦
          hdisp_val g a ▸ ihm _ (@mem_relUCS_succ (G ⧸ A) ↥A _ commA actQA _ _ |>.mp ha (π g))
    have hA_ucs : ∀ a : ↥A, ∃ m : ℕ, a.val ∈ Subgroup.upperCentralSeries G m := fun a ↦
      let ⟨m, hm⟩ := @hQ_uh ↥A commA actQA hLU_QA a; ⟨m, hrel_le_ucs m a hm⟩
    let c := Group.nilpotencyClass (G ⧸ A)
    have hlcs_A : (⊤ : Subgroup G).lowerCentralSeries c ≤ A := by
      rw [← QuotientGroup.ker_mk' A, ← Subgroup.map_eq_bot_iff,
        Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π hπ_surj]
      exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr le_rfl
    obtain ⟨Xset, hXgen, hXfin⟩ := Group.fg_iff.mp ‹Group.FG G›
    let X : Finset G := hXfin.toFinset
    have hX : Subgroup.closure (X : Set G) = ⊤ := by rwa [hXfin.coe_toFinset]
    obtain ⟨F, hF_sub, hF_le⟩ := exists_finset_normalClosure_ge_lcs hX c
    choose m hm using fun w : ↥F ↦ hA_ucs ⟨w.val, hlcs_A (hF_sub w.property)⟩
    let M : ℕ := (Finset.univ : Finset ↥F).sup m
    have hF_ucs : (F : Set G) ⊆ Subgroup.upperCentralSeries G M := fun w hw ↦
      Subgroup.upperCentralSeries_mono G (Finset.le_sup (Finset.mem_univ ⟨w, hw⟩)) (hm ⟨w, hw⟩)
    have hlcs_ucs : (⊤ : Subgroup G).lowerCentralSeries c ≤ Subgroup.upperCentralSeries G M :=
      hF_le.trans (Subgroup.normalClosure_le_normal hF_ucs)
    have htop_ucs : (⊤ : Subgroup G) ≤ Subgroup.upperCentralSeries G (M + c) := by
      simpa only [Subgroup.lowerCentralSeries_zero] using
        lcs_le_ucs_add c 0 (by simpa only [Nat.zero_add] using hlcs_ucs)
    exact ⟨M + c, top_le_iff.mp htop_ucs⟩

namespace Group

/-- **Gruenberg's theorem (finitely generated case)**: every finitely generated solvable Engel
group is nilpotent. -/
theorem isNilpotent_of_fg_of_isSolvable_of_isEngel {G : Type*} [Group G] [Group.FG G]
    [Group.IsSolvable G] [IsEngel G] : IsNilpotent G := by
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := G)
  exact isNilpotent_of_derivedSeries_eq_bot d hd

/-- Every finitely generated solvable Engel group is polycyclic. -/
theorem isPolycyclic_of_fg_of_isSolvable_of_isEngel {G : Type*} [Group G] [Group.FG G]
    [Group.IsSolvable G] [IsEngel G] : IsPolycyclic G :=
  have := isNilpotent_of_fg_of_isSolvable_of_isEngel (G := G)
  IsPolycyclic.of_fg_isNilpotent

/-- A finitely generated group is nilpotent if and only if it is solvable and Engel. -/
theorem isNilpotent_iff_isSolvable_and_isEngel_of_fg {G : Type*} [Group G] [Group.FG G] :
    IsNilpotent G ↔ Group.IsSolvable G ∧ IsEngel G :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
   fun ⟨_, _⟩ ↦ isNilpotent_of_fg_of_isSolvable_of_isEngel⟩

/-- **Gruenberg's theorem**: every solvable Engel group is locally nilpotent. -/
theorem isLocallyNilpotent_of_isSolvable_of_isEngel {G : Type*} [Group G]
    [Group.IsSolvable G] [IsEngel G] : IsLocallyNilpotent G :=
  isLocallyNilpotent_iff_forall_fg.mpr fun H hH ↦
    @isNilpotent_of_fg_of_isSolvable_of_isEngel H _ hH inferInstance inferInstance

/-- A solvable group is locally nilpotent if and only if it is an Engel group. -/
theorem isLocallyNilpotent_iff_isSolvable_and_isEngel_of_isSolvable {G : Type*} [Group G]
    [Group.IsSolvable G] : IsLocallyNilpotent G ↔ IsEngel G :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isLocallyNilpotent_of_isSolvable_of_isEngel⟩

end Group

end GruenbergTheorem

/-! ### 3. Infinite Dihedral Separation Witness -/

namespace DihedralGroup

/-- The infinite dihedral group `DihedralGroup 0` has derived length at most `2`
(`Subgroup.derivedSeries (DihedralGroup 0) 2 = ⊥`), witnessing solvability. -/
theorem derivedSeries_two_zero : Subgroup.derivedSeries (DihedralGroup 0) 2 = ⊥ := by
  have h1 : Subgroup.derivedSeries (DihedralGroup 0) 1 ≤ TauCeti.dihedralRotations 0 := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def, Subgroup.commutator_le]
    rintro x - y -
    have hpar : TauCeti.dihedralReflectionParity 0 ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    cases hxy : ⁅x, y⁆ with
    | r i => exact TauCeti.r_mem_dihedralRotations i
    | sr i =>
      rw [hxy, TauCeti.dihedralReflectionParity_sr] at hpar
      exact absurd (Multiplicative.ofAdd.injective hpar) one_ne_zero
  rw [eq_bot_iff, Subgroup.derivedSeries_succ]
  refine (Subgroup.commutator_mono h1 h1).trans (Subgroup.commutator_le.mpr ?_)
  rintro x hx y hy
  obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hx
  obtain ⟨j, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, r_mul_r, r_mul_r, add_comm]

/-- Closed form for iterated Engel commutators of rotations against reflections in
`DihedralGroup 0`: $[r_i, {}_k s_j] = r_{2^k i}$. -/
theorem engelCommutator_r_sr_zero (i j : ZMod 0) :
    ∀ k : ℕ, engelCommutator (r i) (sr j) k = r ((2 : ZMod 0) ^ k * i)
  | 0 => by simp
  | k + 1 => by
    rw [engelCommutator_succ, engelCommutator_r_sr_zero i j k, commutatorElement_def,
      r_mul_sr, inv_r, sr_mul_r, inv_sr, sr_mul_sr]
    exact congrArg r (by ring)

/-- The infinite dihedral group `DihedralGroup 0` is not an Engel group. -/
theorem not_isEngel_zero : ¬ Group.IsEngel (DihedralGroup 0) := by
  intro h
  obtain ⟨k, hk⟩ := Group.isEngel_iff.mp h (r 1) (sr 0)
  rw [engelCommutator_r_sr_zero, mul_one, one_def] at hk
  exact pow_ne_zero k (by decide : (2 : ℤ) ≠ 0) (r.inj hk)

/-- The infinite dihedral group `DihedralGroup 0` is not locally nilpotent. -/
theorem not_isLocallyNilpotent_zero : ¬ Group.IsLocallyNilpotent (DihedralGroup 0) :=
  fun _ ↦ not_isEngel_zero inferInstance

/-- Separation witness for Gruenberg's theorem: `DihedralGroup 0` is nontrivial, finitely
generated, polycyclic, and solvable, yet neither Engel nor locally nilpotent. -/
theorem fg_isSolvable_and_not_isEngel_and_not_isLocallyNilpotent_zero :
    Nontrivial (DihedralGroup 0) ∧ Group.FG (DihedralGroup 0) ∧
      Group.IsPolycyclic (DihedralGroup 0) ∧ Group.IsSolvable (DihedralGroup 0) ∧
      ¬ Group.IsEngel (DihedralGroup 0) ∧ ¬ Group.IsLocallyNilpotent (DihedralGroup 0) :=
  ⟨⟨1, sr 0, (TauCeti.dihedralSr_ne_one 0).symm⟩, inferInstance, inferInstance, inferInstance,
    not_isEngel_zero, not_isLocallyNilpotent_zero⟩

end DihedralGroup

/-! ### 4. Periodic Torsion Finiteness and Hirsch Length Quotient Invariance -/

namespace Group

section PeriodicTorsionFG

variable {G : Type*} [Group G] [Group.FG G] [IsNilpotent G]

/-- The periodic torsion subgroup `Group.periodicTorsion G` of a finitely generated nilpotent
group `G` is finite. -/
instance instFinitePeriodicTorsionOfFGOfIsNilpotent : Finite ↥(periodicTorsion G) := by
  have : IsPolycyclic G := IsPolycyclic.of_fg_isNilpotent
  exact finite_iff_isMulTorsion_of_isPolycyclic.mpr fun x ↦
    Submonoid.isOfFinOrder_coe.mp (mem_periodicTorsion_iff.mp x.property)

/-- For a finitely generated nilpotent group `G`, `Group.periodicTorsion G` has Hirsch length
`0`. -/
theorem hirschLength_periodicTorsion_eq_zero : hirschLength ↥(periodicTorsion G) = 0 := by
  have : IsPolycyclic G := IsPolycyclic.of_fg_isNilpotent
  exact hirschLength_eq_zero_iff_finite.mpr inferInstance

/-- Quotienting a finitely generated nilpotent group `G` by its finite periodic torsion subgroup
`Group.periodicTorsion G` preserves its Hirsch length. -/
theorem hirschLength_quotient_periodicTorsion :
    hirschLength (G ⧸ periodicTorsion G) = hirschLength G := by
  have : IsPolycyclic G := IsPolycyclic.of_fg_isNilpotent
  rw [hirschLength_eq_add_quotient (periodicTorsion G), hirschLength_periodicTorsion_eq_zero,
    zero_add]

end PeriodicTorsionFG

/-- For any locally nilpotent group `G` (in particular, any finitely generated nilpotent group)
and any `n > 0`, the `n`-th power map `x ↦ x ^ n` is injective on the torsion-free quotient
`G ⧸ Group.periodicTorsion G`. -/
theorem pow_injective_quotient_periodicTorsion {G : Type*} [Group G] [IsLocallyNilpotent G]
    {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun x : G ⧸ periodicTorsion G ↦ x ^ n) :=
  pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree hn

end Group

end
