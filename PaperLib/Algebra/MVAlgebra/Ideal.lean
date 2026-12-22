module

public import PaperLib.Algebra.MVAlgebra.Defs.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Simple
public import Mathlib.Topology.UnitInterval

/-!
# MV-Ideals, Congruences, Quotient MV-Algebras, Belluce Spectrum, and Semisimplicity

Extends `MVAlgebra.Ideal` (from `PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime`) with the
complete ideal frame, generated/principal ideals, `comap`/`map`/`ker`, congruences
(`MVCongruence`), quotients (`Ideal.Quotient`), First/Fourth/Chinese Remainder Isomorphism
Theorems, prime/maximal ideals (`Ideal.isPrime_tfae`), the Belluce spectral map
(`MVAlgebra.belluceOpen`), simple MV-algebras (`MVAlgebra.IsSimple`), Hölder's unique
`unitInterval` embedding, the radical–infinitesimal identity, and Chang–Belluce semisimplicity.
-/

@[expose] public section

namespace MVAlgebra

section BridgeHelpers
variable {A : Type*} [MVAlgebra A]

private lemma mvNSMul_eq_pseudoNSMul (n : ℕ) (x : A) :
    mvNSMul n x = @nsmulRec A ⟨mvZero⟩ ⟨mvAdd⟩ n x := by
  induction n with | zero => rfl | succ n ih => exact congrArg (mvAdd · x) ih

private lemma mvInf_eq_toPseudoMVInf (x y : A) :
    mvInf x y = @Min.min A (MVAlgebra.toPseudoMVAlgebra A).toMin x y :=
  let inst : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  @le_antisymm A inst.toPartialOrder _ _
    (@le_inf A inst.toSemilatticeInf _ _ _ (mvInf_le_left x y) (mvInf_le_right x y))
    (le_mvInf (@inf_le_left A inst.toSemilatticeInf _ _)
      (@inf_le_right A inst.toSemilatticeInf _ _))

private lemma mvSub_eq_toPseudoMVPSubL (x y : A) :
    mvSub x y = @PseudoMVAlgebra.pSubL A (MVAlgebra.toPseudoMVAlgebra A) x y := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [PseudoMVAlgebra.pSubL_def, MVAlgebra.pNegL_toPseudoMVAlgebra,
    MVAlgebra.pMul_toPseudoMVAlgebra, mvSub_def]

private lemma isInfinitesimal_iff_pseudo (x : A) :
    IsInfinitesimal x ↔ @PseudoMVAlgebra.IsInfinitesimal A (MVAlgebra.toPseudoMVAlgebra A) x := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg,
    PseudoMVAlgebra.isInfinitesimal_iff_forall_nsmul_le_pNegL]
  exact forall_congr' fun n ↦ by rw [mvNSMul_eq_pseudoNSMul, MVAlgebra.pNegL_toPseudoMVAlgebra]; rfl

/-- Any MV-homomorphism preserves `mvNSMul`. -/
theorem map_mvNSMul {B : Type*} [MVAlgebra B] (f : MVHom A B) (n : ℕ) (x : A) :
    f (mvNSMul n x) = mvNSMul n (f x) := by
  induction n with
  | zero => exact f.map_mvZero
  | succ n ih => rw [mvNSMul_succ, f.map_mvAdd, ih, mvNSMul_succ]

end BridgeHelpers

/-! ### Ideal Frame, Generated/Principal Ideals, and Functorial Operations -/

namespace Ideal
section LatticeAndOperations
variable {A : Type*} [MVAlgebra A]

/-- Complete lattice structure on `MVAlgebra.Ideal A` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (Ideal A) where
  toPartialOrder := instPartialOrder; toInfSet := instInfSet; toTop := instTop; toBot := instBot
  sup I₁ I₂ := sInf {J : Ideal A | I₁ ≤ J ∧ I₂ ≤ J}
  inf I₁ I₂ := ⟨I₁ ∩ I₂, ⟨I₁.mvZero_mem, I₂.mvZero_mem⟩,
    fun hx hy ↦ ⟨I₁.mvAdd_mem hx.1 hy.1, I₂.mvAdd_mem hx.2 hy.2⟩,
    fun hyx hx ↦ ⟨I₁.mem_of_mvLe hyx hx.1, I₂.mem_of_mvLe hyx hx.2⟩⟩
  sSup s := sInf {J : Ideal A | ∀ I ∈ s, I ≤ J}
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hJ ↦ hJ.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hJ ↦ hJ.2 hx
  sup_le _ _ J h₁ h₂ _ hx := mem_sInf.mp hx J ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2; le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := trivial
  bot_le I _ hx := by rw [mem_bot.mp hx]; exact I.mvZero_mem
  isLUB_sSup _ := ⟨fun I hI _ hx ↦ mem_sInf.mpr fun _ hJ ↦ hJ I hI hx,
    fun J hJ _ hx ↦ mem_sInf.mp hx J hJ⟩
  isGLB_sInf _ := ⟨fun I hI _ hx ↦ mem_sInf.mp hx I hI,
    fun _ hJ _ hx ↦ mem_sInf.mpr fun _ hI ↦ hJ hI hx⟩

@[simp, grind =] lemma mem_inf {I₁ I₂ : Ideal A} {x : A} : x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

private lemma idealOrderIso_map_sSup (s : Set (Ideal A)) :
    let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    idealOrderIsoPseudoMVIdeal A (sSup s) = sSup (idealOrderIsoPseudoMVIdeal A '' s) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A; let e := idealOrderIsoPseudoMVIdeal A
  refine le_antisymm ?_ (sSup_le fun _ ⟨I, hI, hEq⟩ ↦ hEq ▸ e.monotone (le_sSup hI))
  rw [← e.apply_symm_apply (sSup (e '' s)), e.le_iff_le]
  exact sSup_le fun I hI ↦ e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact le_sSup ⟨I, hI, rfl⟩)

/-- Complete Heyting algebra (`Order.Frame`) structure on `MVAlgebra.Ideal A`. -/
instance instFrame : Order.Frame (Ideal A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A; let e := idealOrderIsoPseudoMVIdeal A
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf I s := by
        rw [← e.le_iff_le, map_inf, idealOrderIso_map_sSup]
        refine (PseudoMVIdeal.inf_sSup_le_iSup_inf (e I) (e '' s)).trans (iSup₂_le fun _ h ↦ ?_)
        rcases h with ⟨K, hK, rfl⟩; rw [← map_inf]; exact e.monotone (le_biSup (I ⊓ ·) hK) }

theorem mvNSMul_mem (I : Ideal A) {x : A} (hx : x ∈ I) (n : ℕ) : mvNSMul n x ∈ I := by
  induction n with | zero => exact I.mvZero_mem | succ n ih => exact I.mvAdd_mem ih hx

theorem mvInf_mem_left (I : Ideal A) {x : A} (hx : x ∈ I) (y : A) : mvInf x y ∈ I :=
  I.mem_of_mvLe (mvInf_le_left x y) hx

theorem mvInf_mem_right (I : Ideal A) (x : A) {y : A} (hy : y ∈ I) : mvInf x y ∈ I :=
  I.mem_of_mvLe (mvInf_le_right x y) hy

@[simp, grind =] theorem mvSup_mem_iff (I : Ideal A) {x y : A} : mvSup x y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  ⟨fun h ↦ ⟨I.mem_of_mvLe (mvLe_mvSup_left x y) h, I.mem_of_mvLe (mvLe_mvSup_right x y) h⟩,
   fun ⟨hx, hy⟩ ↦ I.mem_of_mvLe (mvSup_le_mvAdd x y) (I.mvAdd_mem hx hy)⟩

@[simp, grind =] theorem mvAdd_mem_iff (I : Ideal A) {x y : A} : mvAdd x y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  ⟨fun h ↦ ⟨I.mem_of_mvLe (mvLe_mvAdd_left x y) h, I.mem_of_mvLe (mvLe_mvAdd_right x y) h⟩,
   fun ⟨hx, hy⟩ ↦ I.mvAdd_mem hx hy⟩

@[simp, grind =] theorem mvDist_mem_iff (I : Ideal A) {x y : A} :
    mvDist x y ∈ I ↔ mvSub x y ∈ I ∧ mvSub y x ∈ I := I.mvAdd_mem_iff

theorem eq_top_iff_mvOne_mem (I : Ideal A) : I = ⊤ ↔ mvOne ∈ I :=
  ⟨fun h ↦ h ▸ mem_top mvOne,
   fun h1 ↦ ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ I.mem_of_mvLe (mvLe_one x) h1⟩⟩

theorem isProper_iff_ne_top (I : Ideal A) : I.IsProper ↔ I ≠ ⊤ :=
  not_congr I.eq_top_iff_mvOne_mem.symm

theorem isProper_bot_iff_nontrivial : (⊥ : Ideal A).IsProper ↔ Nontrivial A := by
  rw [isProper_iff, mem_bot, nontrivial_iff_mvOne_ne_mvZero]

theorem IsPrime.ne_top {P : Ideal A} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

theorem IsPrime.isProper {P : Ideal A} (hP : P.IsPrime) : P.IsProper :=
  P.isProper_iff_ne_top.mpr hP.1

theorem IsPrime.mem_or_mem {P : Ideal A} (hP : P.IsPrime) {x y : A} (h : mvInf x y ∈ P) :
    x ∈ P ∨ y ∈ P := hP.2 h

theorem IsMaximal.ne_top {M : Ideal A} (hM : M.IsMaximal) : M ≠ ⊤ := hM.1

theorem IsMaximal.isProper {M : Ideal A} (hM : M.IsMaximal) : M.IsProper :=
  M.isProper_iff_ne_top.mpr hM.1

theorem IsMaximal.eq_or_eq_top {M : Ideal A} (hM : M.IsMaximal) {J : Ideal A} (hMJ : M ≤ J) :
    J = M ∨ J = ⊤ := (eq_or_lt_of_le hMJ).imp Eq.symm (fun h ↦ hM.2 h)

/-- MV-ideal generated by a subset `S : Set A`. -/
def span (S : Set A) : Ideal A := sInf {I : Ideal A | S ⊆ I}

lemma span_def (S : Set A) : span S = sInf {I : Ideal A | S ⊆ I} := rfl

lemma subset_span (S : Set A) : S ⊆ span S := fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI hx

@[simp, grind =] lemma span_le {S : Set A} {I : Ideal A} : span S ≤ I ↔ S ⊆ I :=
  ⟨fun h _ hx ↦ h (subset_span S hx), fun h _ hx ↦ mem_sInf.mp hx I h⟩

/-- Galois insertion between `Ideal.span` and coercion to `Set A`. -/
def gi : GaloisInsertion (span : Set A → Ideal A) SetLike.coe :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h)
    (fun _ _ h ↦ span_le.mpr (h.trans (subset_span _))) subset_span
    fun I ↦ le_antisymm (span_le.mpr Set.Subset.rfl) (subset_span (I : Set A))

@[simp] lemma span_eq_self (I : Ideal A) : span (I : Set A) = I := gi.l_u_eq I

lemma span_union (S T : Set A) : span (S ∪ T) = span S ⊔ span T := gi.gc.l_sup

/-- Constructive finite-sum membership characterization of `span S`. -/
theorem mem_span_iff {S : Set A} {x : A} :
    x ∈ span S ↔ ∃ l : List A, (∀ a ∈ l, a ∈ S) ∧ mvLe x (l.foldr mvAdd mvZero) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A; let e := idealOrderIsoPseudoMVIdeal A
  have hfold (l : List A) : l.foldr mvAdd mvZero = l.sum := by
    induction l with | nil => rfl | cons a l ih => exact congrArg (mvAdd a) ih
  have hspan : e (span S) = PseudoMVIdeal.span S := le_antisymm
    (by rw [← e.apply_symm_apply (PseudoMVIdeal.span S), e.le_iff_le, span_le]
        exact fun a ha ↦
          (mem_idealOrderIsoPseudoMVIdeal_symm _ a).mpr (PseudoMVIdeal.subset_span S ha))
    (PseudoMVIdeal.span_le.mpr fun a ha ↦
      (mem_idealOrderIsoPseudoMVIdeal _ a).mpr (subset_span S ha))
  rw [← mem_idealOrderIsoPseudoMVIdeal, hspan, PseudoMVIdeal.mem_span_iff]
  exact exists_congr fun l ↦ and_congr_right fun _ ↦ by rw [hfold l]; rfl

/-- Membership in a directed supremum of MV-ideals reduces to membership in some member. -/
theorem mem_sSup_of_directedOn {s : Set (Ideal A)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : A} : x ∈ sSup s ↔ ∃ I ∈ s, x ∈ I := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A; let e := idealOrderIsoPseudoMVIdeal A
  have hdir' : DirectedOn (· ≤ ·) (e '' s) := by
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    obtain ⟨K, hK, hIK, hJK⟩ := hdir I hI J hJ
    exact ⟨e K, ⟨K, hK, rfl⟩, e.monotone hIK, e.monotone hJK⟩
  rw [← mem_idealOrderIsoPseudoMVIdeal, idealOrderIso_map_sSup,
    PseudoMVIdeal.mem_sSup_of_directedOn (hne.image e) hdir']
  simp only [Set.mem_image, exists_exists_and_eq_and]; rfl

/-- Principal MV-ideal generated by `a : A`: `{x | ∃ n : ℕ, mvLe x (mvNSMul n a)}`. -/
def principal (a : A) : Ideal A :=
  ⟨{x : A | ∃ n : ℕ, mvLe x (mvNSMul n a)}, ⟨0, mvLe_refl mvZero⟩,
   fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, (mvNSMul_add m n a).symm ▸ mvAdd_mono hm hn⟩,
   fun hyx ⟨n, hn⟩ ↦ ⟨n, mvLe_trans hyx hn⟩⟩

lemma principal_def (a : A) :
    (principal a : Set A) = {x : A | ∃ n : ℕ, mvLe x (mvNSMul n a)} := rfl

@[simp, grind =] theorem mem_principal_iff {a x : A} :
    x ∈ principal a ↔ ∃ n : ℕ, mvLe x (mvNSMul n a) := Iff.rfl

theorem mem_principal_self (a : A) : a ∈ principal a := ⟨1, (mvNSMul_one a).symm ▸ mvLe_refl a⟩

@[simp, grind =] theorem principal_le_iff {a : A} {I : Ideal A} : principal a ≤ I ↔ a ∈ I :=
  ⟨fun h ↦ h (mem_principal_self a), fun ha _ ⟨n, hx⟩ ↦ I.mem_of_mvLe hx (I.mvNSMul_mem ha n)⟩

@[simp] theorem span_singleton (a : A) : span ({a} : Set A) = principal a :=
  le_antisymm (span_le.mpr (Set.singleton_subset_iff.mpr (mem_principal_self a)))
    (principal_le_iff.mpr (subset_span _ (Set.mem_singleton a)))

@[simp] theorem principal_mvZero : principal (mvZero : A) = ⊥ :=
  le_antisymm (principal_le_iff.mpr (Ideal.mvZero_mem ⊥)) bot_le

@[simp] theorem principal_mvOne : principal (mvOne : A) = ⊤ :=
  eq_top_iff.mpr ((eq_top_iff_mvOne_mem _).mpr (mem_principal_self mvOne)).ge

theorem principal_inf (a b : A) : principal a ⊓ principal b = principal (mvInf a b) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A; let e := idealOrderIsoPseudoMVIdeal A
  have hprinc (u : A) : e (principal u) = PseudoMVIdeal.principal u := by
    ext x; rw [mem_idealOrderIsoPseudoMVIdeal, mem_principal_iff, PseudoMVIdeal.mem_principal]
    exact exists_congr fun n ↦ by rw [mvNSMul_eq_pseudoNSMul]; rfl
  apply e.injective
  rw [map_inf, hprinc, hprinc, hprinc, PseudoMVIdeal.principal_inf, mvInf_eq_toPseudoMVInf]

theorem principal_sup_eq_mvSup (a b : A) : principal a ⊔ principal b = principal (mvSup a b) :=
  le_antisymm
    (sup_le (principal_le_iff.mpr ⟨1, (mvNSMul_one (mvSup a b)).symm ▸ mvLe_mvSup_left a b⟩)
      (principal_le_iff.mpr ⟨1, (mvNSMul_one (mvSup a b)).symm ▸ mvLe_mvSup_right a b⟩))
    (principal_le_iff.mpr ((principal a ⊔ principal b).mvSup_mem_iff.mpr
      ⟨(@le_sup_left (Ideal A) _ _ _) (mem_principal_self a),
       (@le_sup_right (Ideal A) _ _ _) (mem_principal_self b)⟩))

theorem principal_sup_eq_mvAdd (a b : A) : principal a ⊔ principal b = principal (mvAdd a b) :=
  le_antisymm
    (sup_le (principal_le_iff.mpr ⟨1, (mvNSMul_one (mvAdd a b)).symm ▸ mvLe_mvAdd_left a b⟩)
      (principal_le_iff.mpr ⟨1, (mvNSMul_one (mvAdd a b)).symm ▸ mvLe_mvAdd_right a b⟩))
    (principal_le_iff.mpr ((principal a ⊔ principal b).mvAdd_mem
      ((@le_sup_left (Ideal A) _ _ _) (mem_principal_self a))
      ((@le_sup_right (Ideal A) _ _ _) (mem_principal_self b))))

/-- Every element of `I ⊔ J` is bounded by `mvAdd u v` for some `u ∈ I` and `v ∈ J`. -/
theorem mem_sup_iff {I J : Ideal A} {x : A} :
    x ∈ I ⊔ J ↔ ∃ u ∈ I, ∃ v ∈ J, mvLe x (mvAdd u v) := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu, v, hv, hle⟩ ↦ (I ⊔ J).mem_of_mvLe hle
    ((I ⊔ J).mvAdd_mem ((@le_sup_left (Ideal A) _ _ _) hu) ((@le_sup_right (Ideal A) _ _ _) hv))⟩
  obtain ⟨l, hl, hxl⟩ := mem_span_iff.mp (by rwa [span_union, span_eq_self, span_eq_self] :
    x ∈ span ((I : Set A) ∪ J))
  suffices ∀ ys : List A, (∀ a ∈ ys, a ∈ (I : Set A) ∪ J) →
      ∃ u ∈ I, ∃ v ∈ J, ys.foldr mvAdd mvZero = mvAdd u v by
    obtain ⟨u, hu, v, hv, hsum⟩ := this l hl; exact ⟨u, hu, v, hv, hsum ▸ hxl⟩
  intro ys; induction ys with
  | nil => exact fun _ ↦ ⟨mvZero, I.mvZero_mem, mvZero, J.mvZero_mem, (mvAdd_zero mvZero).symm⟩
  | cons a ys ih =>
    intro hys; obtain ⟨u, hu, v, hv, heq⟩ := ih fun b hb ↦ hys b (List.mem_cons_of_mem a hb)
    rcases hys a List.mem_cons_self with haI | haJ
    · exact ⟨mvAdd a u, I.mvAdd_mem haI hu, v, hv, by rw [List.foldr_cons, heq, mvAdd_assoc]⟩
    · exact ⟨u, hu, mvAdd a v, J.mvAdd_mem haJ hv,
        by rw [List.foldr_cons, heq, ← mvAdd_assoc, mvAdd_comm a u, mvAdd_assoc]⟩
end LatticeAndOperations

section FunctorialIdeals
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]

/-- Preimage ideal `f ⁻¹' J` along an MV-homomorphism `f : MVHom A B`. -/
def comap (f : MVHom A B) (J : Ideal B) : Ideal A :=
  ⟨f ⁻¹' J, by rw [Set.mem_preimage, f.map_mvZero]; exact J.mvZero_mem,
   fun hx hy ↦ by rw [Set.mem_preimage, f.map_mvAdd]; exact J.mvAdd_mem hx hy,
   fun hyx hx ↦ J.mem_of_mvLe (f.map_mvLe hyx) hx⟩

@[simp, grind =] lemma mem_comap {f : MVHom A B} {J : Ideal B} {x : A} :
    x ∈ J.comap f ↔ f x ∈ J := Iff.rfl

lemma comap_def (f : MVHom A B) (J : Ideal B) : (J.comap f : Set A) = f ⁻¹' J := rfl

theorem comap_isPrime (f : MVHom A B) {P : Ideal B} (hP : P.IsPrime) : (P.comap f).IsPrime := by
  refine ⟨fun htop ↦ hP.isProper ?_, fun x y hxy ↦ ?_⟩
  · have h1 : mvOne ∈ P.comap f := htop ▸ mem_top mvOne; rwa [mem_comap, f.map_mvOne] at h1
  · rw [mem_comap, f.map_mvInf] at hxy; exact hP.mem_or_mem hxy

/-- Generated image ideal `span (f '' I)` along an MV-homomorphism `f : MVHom A B`. -/
def map (f : MVHom A B) (I : Ideal A) : Ideal B := span (f '' I)

lemma map_def (f : MVHom A B) (I : Ideal A) : I.map f = span (f '' I) := rfl

theorem gc_map_comap (f : MVHom A B) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

theorem mem_map_iff {f : MVHom A B} {I : Ideal A} {y : B} :
    y ∈ I.map f ↔ ∃ x ∈ I, mvLe y (f x) := by
  rw [map_def, mem_span_iff]
  refine ⟨fun ⟨l, hl, hyl⟩ ↦ ?_, fun ⟨x, hxI, hyx⟩ ↦
    ⟨[f x], fun _ ha ↦ (List.mem_singleton.mp ha) ▸ ⟨x, hxI, rfl⟩, by simpa using hyx⟩⟩
  suffices ∀ ys : List B, (∀ b ∈ ys, b ∈ f '' I) → ∃ x ∈ I, ys.foldr mvAdd mvZero = f x by
    obtain ⟨x, hxI, hxeq⟩ := this l hl; exact ⟨x, hxI, hxeq ▸ hyl⟩
  intro ys; induction ys with
  | nil => exact fun _ ↦ ⟨mvZero, I.mvZero_mem, f.map_mvZero.symm⟩
  | cons c ys ih =>
    intro hys; obtain ⟨x₁, hx₁, hcx₁⟩ := hys c List.mem_cons_self
    obtain ⟨x₂, hx₂, hx₂eq⟩ := ih fun d hd ↦ hys d (List.mem_cons_of_mem c hd)
    exact ⟨mvAdd x₁ x₂, I.mvAdd_mem hx₁ hx₂, by rw [List.foldr_cons, ← hcx₁, hx₂eq, f.map_mvAdd]⟩

theorem mem_map_iff_of_surjective {f : MVHom A B} (hf : Function.Surjective f)
    {I : Ideal A} {y : B} : y ∈ I.map f ↔ ∃ x ∈ I, f x = y := by
  rw [mem_map_iff]
  refine ⟨fun ⟨x, hxI, hyx⟩ ↦ ?_, fun ⟨x, hxI, hxy⟩ ↦ ⟨x, hxI, hxy ▸ mvLe_refl _⟩⟩
  obtain ⟨z, rfl⟩ := hf y; refine ⟨mvInf z x, I.mvInf_mem_right z hxI, ?_⟩
  rw [f.map_mvInf]; exact mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl _) hyx)

/-- Kernel ideal `ker f = {x | f x = mvZero}` of an MV-homomorphism `f : MVHom A B`. -/
def ker (f : MVHom A B) : Ideal A := (⊥ : Ideal B).comap f

lemma ker_def (f : MVHom A B) : ker f = (⊥ : Ideal B).comap f := rfl

@[simp, grind =] theorem mem_ker {f : MVHom A B} {x : A} : x ∈ ker f ↔ f x = mvZero := mem_bot

theorem ker_eq_bot_iff_injective (f : MVHom A B) : ker f = ⊥ ↔ Function.Injective f := by
  refine ⟨fun hker x y hxy ↦ ?_, fun hinj ↦ ext fun x ↦ ?_⟩
  · have hd : mvDist x y ∈ ker f := by
      rw [mem_ker, mvDist_def, f.map_mvAdd, f.map_mvSub, f.map_mvSub, hxy, mvSub_self, mvAdd_zero]
    rwa [hker, mem_bot, mvDist_eq_zero_iff] at hd
  · rw [mem_ker, mem_bot, ← f.map_mvZero, hinj.eq_iff]
end FunctorialIdeals
end Ideal
end MVAlgebra

/-! ### MV-Congruences, Quotients, and Isomorphism Theorems -/

/-- A *congruence* on an MV-algebra `A` is an equivalence relation compatible with `mvAdd` and
`mvNeg`. -/
structure MVCongruence (A : Type*) [MVAlgebra A] extends Setoid A where
  /-- Compatibility with `mvAdd`. -/
  mvAdd' : ∀ {x₁ y₁ x₂ y₂ : A},
    r x₁ y₁ → r x₂ y₂ → r (MVAlgebra.mvAdd x₁ x₂) (MVAlgebra.mvAdd y₁ y₂)
  /-- Compatibility with `mvNeg`. -/
  mvNeg' : ∀ {x y : A}, r x y → r (MVAlgebra.mvNeg x) (MVAlgebra.mvNeg y)

/-- Underlying `Setoid` of an `MVCongruence`. -/
add_decl_doc MVCongruence.toSetoid

namespace MVCongruence
variable {A : Type*} [MVAlgebra A]

instance instSetLike : SetLike (MVCongruence A) (A × A) where
  coe c := {p : A × A | c.r p.1 p.2}
  coe_injective c₁ c₂ h := by
    cases c₁; cases c₂; congr; ext x y; exact Set.ext_iff.mp h (x, y)

instance instPartialOrder : PartialOrder (MVCongruence A) := PartialOrder.ofSetLike (MVCongruence A)

@[simp, grind =] lemma mem_iff {c : MVCongruence A} {x y : A} : (x, y) ∈ c ↔ c.r x y := Iff.rfl

@[ext] lemma ext {c₁ c₂ : MVCongruence A}
    (h : ∀ x y : A, (x, y) ∈ c₁ ↔ (x, y) ∈ c₂) : c₁ = c₂ := SetLike.ext fun ⟨x, y⟩ ↦ h x y

/-- Zero-class MV-ideal `{x | (x, mvZero) ∈ c}` of a congruence `c`. -/
def toIdeal (c : MVCongruence A) : MVAlgebra.Ideal A :=
  ⟨{x : A | c.r x MVAlgebra.mvZero}, c.iseqv.refl MVAlgebra.mvZero,
   fun hx hy ↦ (MVAlgebra.mvAdd_zero (MVAlgebra.mvZero : A)) ▸ c.mvAdd' hx hy,
   fun {x y} hyx hx ↦ by
    have hinf := c.mvNeg' (c.mvAdd' (c.mvNeg' (c.mvAdd' (c.mvNeg' (c.mvNeg' (c.iseqv.refl y)))
      (c.mvNeg' hx))) (c.mvNeg' hx))
    have h1 : MVAlgebra.mvInf y x = y := MVAlgebra.mvLe_antisymm (MVAlgebra.mvInf_le_left y x)
      (MVAlgebra.le_mvInf (MVAlgebra.mvLe_refl y) hyx)
    have h2 : MVAlgebra.mvInf y MVAlgebra.mvZero = MVAlgebra.mvZero :=
      MVAlgebra.mvLe_zero_iff.mp (MVAlgebra.mvInf_le_right y MVAlgebra.mvZero)
    exact (h1 ▸ h2 ▸ hinf : c.r y MVAlgebra.mvZero)⟩

@[simp, grind =] lemma mem_toIdeal {c : MVCongruence A} {x : A} :
    x ∈ c.toIdeal ↔ (x, MVAlgebra.mvZero) ∈ c := Iff.rfl

/-- Every MV-congruence is determined by Chang's distance into its zero-class ideal. -/
theorem mem_iff_mvDist_mem_toIdeal (c : MVCongruence A) (x y : A) :
    (x, y) ∈ c ↔ MVAlgebra.mvDist x y ∈ c.toIdeal := by
  refine ⟨fun hxy ↦ ?_, fun hd ↦ ?_⟩
  · have hsub (a b u v : A) (h1 : c.r a b) (h2 : c.r u v) :
        c.r (MVAlgebra.mvSub a u) (MVAlgebra.mvSub b v) :=
      c.mvNeg' (c.mvAdd' (c.mvNeg' h1) (c.mvNeg' (c.mvNeg' h2)))
    have h := c.mvAdd' (hsub x y y y hxy (c.iseqv.refl y)) (hsub y y x y (c.iseqv.refl y) hxy)
    rwa [MVAlgebra.mvSub_self, MVAlgebra.mvAdd_zero] at h
  · rw [MVAlgebra.Ideal.mvDist_mem_iff] at hd
    have h1 : c.r (MVAlgebra.mvSup x y) y := by
      rw [MVAlgebra.mvSup_eq_mvSub_mvAdd]
      simpa only [MVAlgebra.zero_mvAdd] using c.mvAdd' hd.1 (c.iseqv.refl y)
    have h2 : c.r (MVAlgebra.mvSup y x) x := by
      rw [MVAlgebra.mvSup_eq_mvSub_mvAdd]
      simpa only [MVAlgebra.zero_mvAdd] using c.mvAdd' hd.2 (c.iseqv.refl x)
    rw [MVAlgebra.mvSup_comm] at h2; exact c.iseqv.trans (c.iseqv.symm h2) h1

end MVCongruence

namespace MVAlgebra.Ideal
section QuotientConstruction
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]

/-- Equivalence relation `x ~_I y ↔ mvDist x y ∈ I` determined by an MV-ideal `I`. -/
def setoid (I : Ideal A) : Setoid A :=
  ⟨fun x y ↦ mvDist x y ∈ I, ⟨fun _ ↦ by rw [mvDist_self]; exact I.mvZero_mem,
    fun h ↦ by rwa [mvDist_comm],
    fun hxy hyz ↦ I.mem_of_mvLe (mvDist_triangle _ _ _) (I.mvAdd_mem hxy hyz)⟩⟩

@[simp] theorem setoid_rel_iff (I : Ideal A) (x y : A) : I.setoid.r x y ↔ mvDist x y ∈ I := Iff.rfl

/-- MV-congruence associated to an MV-ideal `I`. -/
def toCongruence (I : Ideal A) : MVCongruence A :=
  ⟨I.setoid, fun hx hy ↦ I.mem_of_mvLe (mvDist_mvAdd_le _ _ _ _) (I.mvAdd_mem hx hy),
   fun h ↦ by simpa only [setoid_rel_iff, mvDist_mvNeg] using h⟩

@[simp] lemma toIdeal_toCongruence (I : Ideal A) : I.toCongruence.toIdeal = I :=
  ext fun _ ↦ by simp [toCongruence]

/-- Quotient carrier `A / I` modulo `I.setoid`. -/
def Quotient (I : Ideal A) : Type _ := _root_.Quotient I.setoid

/-- Canonical projection `A → A / I`. -/
def quotientMk (I : Ideal A) (x : A) : I.Quotient := _root_.Quotient.mk I.setoid x

lemma quotientMk_def (I : Ideal A) (x : A) : I.quotientMk x = _root_.Quotient.mk I.setoid x := rfl

theorem quotientMk_surjective (I : Ideal A) : Function.Surjective I.quotientMk :=
  _root_.Quotient.mk_surjective

@[elab_as_elim] theorem quotient_induction_on {I : Ideal A} {motive : I.Quotient → Prop}
    (q : I.Quotient) (h : ∀ x : A, motive (I.quotientMk x)) : motive q :=
  _root_.Quotient.inductionOn q h

@[simp, grind =] theorem quotientMk_eq_iff (I : Ideal A) {x y : A} :
    I.quotientMk x = I.quotientMk y ↔ mvDist x y ∈ I := @_root_.Quotient.eq A I.setoid x y

/-- Induced `MVAlgebra` structure on the quotient `I.Quotient`. -/
instance instMVAlgebraQuotient (I : Ideal A) : MVAlgebra I.Quotient where
  mvAdd := _root_.Quotient.map₂ (sa := I.setoid) (sb := I.setoid) (sc := I.setoid) mvAdd
    fun _ _ hx _ _ hy ↦ I.toCongruence.mvAdd' hx hy
  mvNeg := _root_.Quotient.map (sa := I.setoid) (sb := I.setoid) mvNeg
    fun _ _ hxy ↦ I.toCongruence.mvNeg' hxy
  mvZero := I.quotientMk mvZero
  mvAdd_assoc q₁ q₂ q₃ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    quotient_induction_on q₃ fun z ↦ congrArg I.quotientMk (mvAdd_assoc x y z)
  mvAdd_comm q₁ q₂ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    congrArg I.quotientMk (mvAdd_comm x y)
  mvAdd_zero q := quotient_induction_on q fun x ↦ congrArg I.quotientMk (mvAdd_zero x)
  mvNeg_neg q := quotient_induction_on q fun x ↦ congrArg I.quotientMk (mvNeg_neg x)
  mvAdd_neg_zero q := quotient_induction_on q fun x ↦ congrArg I.quotientMk (mvAdd_neg_zero x)
  lukasiewicz q₁ q₂ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    congrArg I.quotientMk (lukasiewicz x y)

section WithIdeal
variable (I : Ideal A)
/-- Canonical surjective quotient MV-homomorphism `A → I.Quotient`. -/
def quotientMkHom : MVHom A I.Quotient := ⟨I.quotientMk, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma quotientMkHom_apply (x : A) : I.quotientMkHom x = I.quotientMk x := rfl

theorem quotientMkHom_surjective : Function.Surjective I.quotientMkHom := I.quotientMk_surjective

@[simp, grind =] lemma quotientMk_mvZero : I.quotientMk mvZero = mvZero := rfl

@[simp, grind =] lemma quotientMk_mvOne : I.quotientMk mvOne = mvOne := rfl

@[simp, grind =] lemma quotientMk_mvNeg (x : A) :
    I.quotientMk (mvNeg x) = mvNeg (I.quotientMk x) := rfl

@[simp, grind =] lemma quotientMk_mvAdd (x y : A) :
    I.quotientMk (mvAdd x y) = mvAdd (I.quotientMk x) (I.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvMul (x y : A) :
    I.quotientMk (mvMul x y) = mvMul (I.quotientMk x) (I.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvSub (x y : A) :
    I.quotientMk (mvSub x y) = mvSub (I.quotientMk x) (I.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvSup (x y : A) :
    I.quotientMk (mvSup x y) = mvSup (I.quotientMk x) (I.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvInf (x y : A) :
    I.quotientMk (mvInf x y) = mvInf (I.quotientMk x) (I.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvNSMul (n : ℕ) (x : A) :
    I.quotientMk (mvNSMul n x) = mvNSMul n (I.quotientMk x) := map_mvNSMul I.quotientMkHom n x

@[simp, grind =] theorem quotientMk_eq_zero_iff {x : A} : I.quotientMk x = mvZero ↔ x ∈ I := by
  rw [← I.quotientMk_mvZero, I.quotientMk_eq_iff, mvDist_zero_right]

@[simp] theorem ker_quotientMkHom : ker I.quotientMkHom = I := ext fun _ ↦ I.quotientMk_eq_zero_iff

@[simp, grind =] theorem quotientMk_mvLe_iff {x y : A} :
    mvLe (I.quotientMk x) (I.quotientMk y) ↔ mvSub x y ∈ I := by
  rw [mvLe_iff_mvSub_eq_zero, ← I.quotientMk_mvSub, I.quotientMk_eq_zero_iff]

theorem nontrivial_quotient_iff_isProper : Nontrivial I.Quotient ↔ I.IsProper := by
  rw [nontrivial_iff_mvOne_ne_mvZero, ← I.quotientMk_mvOne, ne_eq, I.quotientMk_eq_zero_iff,
    isProper_iff]

/-- Universal quotient factorization descending `f : MVHom A B` with `I ≤ ker f`. -/
def quotientLift (f : MVHom A B) (hf : I ≤ ker f) : MVHom I.Quotient B where
  toFun := @_root_.Quotient.lift A B I.setoid f fun x y hxy ↦ by
    have h0 : f (mvDist x y) = mvZero := hf hxy
    rwa [mvDist_def, f.map_mvAdd, f.map_mvSub, f.map_mvSub, ← mvDist_def, mvDist_eq_zero_iff] at h0
  map_mvZero' := f.map_mvZero
  map_mvNeg' q := quotient_induction_on q fun x ↦ f.map_mvNeg x
  map_mvAdd' q₁ q₂ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    f.map_mvAdd x y

@[simp, grind =] lemma quotientLift_quotientMk (f : MVHom A B) (hf : I ≤ ker f) (x : A) :
    I.quotientLift f hf (I.quotientMk x) = f x := rfl

@[simp] lemma quotientLift_comp_quotientMkHom (f : MVHom A B) (hf : I ≤ ker f) :
    (I.quotientLift f hf).comp I.quotientMkHom = f := MVHom.ext fun _ ↦ rfl

theorem quotientLift_unique {f : MVHom A B} (hf : I ≤ ker f)
    {g : MVHom I.Quotient B} (hg : g.comp I.quotientMkHom = f) : g = I.quotientLift f hf := by
  ext q; induction q using quotient_induction_on with | _ x => exact DFunLike.congr_fun hg x

variable (B) in
/-- Universal mapping property of `I.Quotient`: homomorphisms out of `I.Quotient` correspond
bijectively to homomorphisms out of `A` vanishing on `I`. -/
def quotientLiftEquiv : {f : MVHom A B // I ≤ ker f} ≃ MVHom I.Quotient B :=
  ⟨fun f ↦ I.quotientLift f.val f.property,
   fun g ↦ ⟨g.comp I.quotientMkHom, fun x hx ↦ by
     rw [mem_ker, MVHom.comp_apply, quotientMkHom_apply, I.quotientMk_eq_zero_iff.mpr hx,
       g.map_mvZero]⟩,
   fun f ↦ Subtype.ext (I.quotientLift_comp_quotientMkHom f.val f.property),
   fun g ↦ (I.quotientLift_unique _ rfl).symm⟩

@[simp, grind =] lemma quotientLiftEquiv_apply (f : {f : MVHom A B // I ≤ ker f}) :
    I.quotientLiftEquiv B f = I.quotientLift f.val f.property := rfl

@[simp, grind =] lemma coe_quotientLiftEquiv_symm_apply (g : MVHom I.Quotient B) :
    ((I.quotientLiftEquiv B).symm g : MVHom A B) = g.comp I.quotientMkHom := rfl

theorem comap_map_quotientMkHom {J : Ideal A} (hIJ : I ≤ J) :
    (J.map I.quotientMkHom).comap I.quotientMkHom = J := by
  ext x; rw [mem_comap, mem_map_iff_of_surjective I.quotientMkHom_surjective]
  refine ⟨fun ⟨y, hyJ, heq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [quotientMkHom_apply, quotientMkHom_apply, I.quotientMk_eq_iff, mvDist_mem_iff] at heq
  exact (mvSub_mvAdd_mvInf x y) ▸ J.mvAdd_mem (hIJ heq.2) (J.mvInf_mem_right x hyJ)

@[simp] theorem map_comap_quotientMkHom (K : Ideal I.Quotient) :
    (K.comap I.quotientMkHom).map I.quotientMkHom = K := by
  ext q; rw [mem_map_iff_of_surjective I.quotientMkHom_surjective]
  refine ⟨fun ⟨_, hx, hxeq⟩ ↦ hxeq ▸ hx, fun hq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := I.quotientMkHom_surjective q; exact ⟨x, hq, rfl⟩

/-- **Fourth Isomorphism Theorem**: order isomorphism `{J // I ≤ J} ≃o Ideal I.Quotient`. -/
def quotientIdealOrderIso : {J : Ideal A // I ≤ J} ≃o Ideal I.Quotient where
  toFun J := J.val.map I.quotientMkHom
  invFun K := ⟨K.comap I.quotientMkHom, fun x hx ↦ by
    rw [mem_comap, quotientMkHom_apply, I.quotientMk_eq_zero_iff.mpr hx]; exact K.mvZero_mem⟩
  left_inv J := Subtype.ext (I.comap_map_quotientMkHom J.property)
  right_inv K := I.map_comap_quotientMkHom K
  map_rel_iff' {J₁ J₂} := ⟨fun h ↦ by
    change J₁.val.map I.quotientMkHom ≤ J₂.val.map I.quotientMkHom at h
    have h' := (gc_map_comap I.quotientMkHom).monotone_u h
    rwa [I.comap_map_quotientMkHom J₁.property, I.comap_map_quotientMkHom J₂.property] at h',
    fun h ↦ (gc_map_comap I.quotientMkHom).monotone_l h⟩

lemma quotientIdealOrderIso_apply (J : {J : Ideal A // I ≤ J}) :
    I.quotientIdealOrderIso J = J.val.map I.quotientMkHom := rfl

@[simp, grind =] lemma coe_quotientIdealOrderIso_symm_apply (K : Ideal I.Quotient) :
    (I.quotientIdealOrderIso.symm K : Ideal A) = K.comap I.quotientMkHom := rfl

@[simp, grind =] lemma quotientMk_mem_quotientIdealOrderIso (J : {J : Ideal A // I ≤ J}) (x : A) :
    I.quotientMk x ∈ I.quotientIdealOrderIso J ↔ x ∈ J.val := by
  rw [quotientIdealOrderIso_apply, ← quotientMkHom_apply, ← mem_comap,
    I.comap_map_quotientMkHom J.property]

@[simp] lemma quotientIdealOrderIso_bot : I.quotientIdealOrderIso ⟨I, le_rfl⟩ = ⊥ := by
  ext q; induction q using quotient_induction_on with | _ x =>
  rw [quotientMk_mem_quotientIdealOrderIso, mem_bot, quotientMk_eq_zero_iff]

@[simp] lemma quotientIdealOrderIso_top : I.quotientIdealOrderIso ⟨⊤, le_top⟩ = ⊤ := by
  ext q; induction q using quotient_induction_on with | _ x =>
  exact ⟨fun _ ↦ mem_top _, fun _ ↦ (I.quotientMk_mem_quotientIdealOrderIso ⟨⊤, le_top⟩ x).mpr
    trivial⟩

/-- The Fourth Isomorphism Theorem preserves and reflects `IsPrime`. -/
theorem isPrime_quotientIdealOrderIso_iff (J : {J : Ideal A // I ≤ J}) :
    (I.quotientIdealOrderIso J).IsPrime ↔ J.val.IsPrime := by
  rw [isPrime_iff, isPrime_iff]
  refine and_congr ?_ ⟨fun hp x y hxy ↦ ?_, fun hp q₁ q₂ hq ↦ ?_⟩
  · rw [← I.quotientIdealOrderIso_top]
    exact I.quotientIdealOrderIso.injective.ne_iff.trans Subtype.ext_iff.not
  · exact (hp (by rwa [← quotientMk_mvInf, quotientMk_mem_quotientIdealOrderIso])).imp
      (I.quotientMk_mem_quotientIdealOrderIso J x).mp
      (I.quotientMk_mem_quotientIdealOrderIso J y).mp
  · induction q₁ using quotient_induction_on with | _ x =>
    induction q₂ using quotient_induction_on with | _ y =>
    rw [← quotientMk_mvInf, quotientMk_mem_quotientIdealOrderIso] at hq
    exact (hp hq).imp (I.quotientMk_mem_quotientIdealOrderIso J x).mpr
      (I.quotientMk_mem_quotientIdealOrderIso J y).mpr

/-- The Fourth Isomorphism Theorem preserves and reflects `IsMaximal`. -/
theorem isMaximal_quotientIdealOrderIso_iff (J : {J : Ideal A // I ≤ J}) :
    (I.quotientIdealOrderIso J).IsMaximal ↔ J.val.IsMaximal := by
  let e := I.quotientIdealOrderIso; rw [isMaximal_iff, isMaximal_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, fun K hJK ↦ congrArg Subtype.val (e.injective
    ((hmax (e.lt_iff_lt.mpr (show J < ⟨K, J.property.trans hJK.le⟩ from hJK))).trans
      I.quotientIdealOrderIso_top.symm))⟩,
    fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne (congrArg Subtype.val (e.injective
      (htop.trans I.quotientIdealOrderIso_top.symm))), fun L hJL ↦ ?_⟩⟩
  · rw [show J = ⟨⊤, le_top⟩ from Subtype.ext htop]; exact I.quotientIdealOrderIso_top
  · have hlt : J < e.symm L := by
      have h' := e.symm.lt_iff_lt.mpr hJL; rwa [e.symm_apply_apply] at h'
    rw [← e.apply_symm_apply L, show e.symm L = ⟨⊤, le_top⟩ from Subtype.ext (hmax hlt),
      I.quotientIdealOrderIso_top]
end WithIdeal
/-- **First Isomorphism Theorem**: for any `f : MVHom A B`, `(ker f).Quotient ≃ Set.range f`. -/
noncomputable def quotientKerEquivRange (f : MVHom A B) : (ker f).Quotient ≃ Set.range f :=
  Equiv.ofBijective
    (fun q ↦ ⟨(ker f).quotientLift f le_rfl q,
      by induction q using quotient_induction_on with | _ x => exact ⟨x, rfl⟩⟩)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using quotient_induction_on with | _ x =>
      induction q₂ using quotient_induction_on with | _ y =>
      have hxy : f x = f y := congrArg Subtype.val hq
      rw [quotientMk_eq_iff, mem_ker, mvDist_def, f.map_mvAdd, f.map_mvSub, f.map_mvSub, hxy,
        mvSub_self, mvAdd_zero],
     fun ⟨_, x, hx⟩ ↦ ⟨(ker f).quotientMk x, Subtype.ext hx⟩⟩

@[simp, grind =] lemma coe_quotientKerEquivRange_quotientMk (f : MVHom A B) (x : A) :
    (quotientKerEquivRange f ((ker f).quotientMk x) : B) = f x := rfl

private lemma mvSup_mvInf_one_zero (x y : B) : mvSup (mvInf x mvOne) (mvInf y mvZero) = x := by
  rw [mvLe_antisymm (mvInf_le_left x mvOne) (le_mvInf (mvLe_refl x) (mvLe_one x)),
    mvLe_zero_iff.mp (mvInf_le_right y mvZero), mvSup_comm, mvSup_eq_right_of_mvLe (zero_mvLe x)]

/-- **Chinese Remainder Theorem**: when `I ⊔ J = ⊤`, `x ↦ (I.quotientMk x, J.quotientMk x)`
induces a bijection `(I ⊓ J).Quotient ≃ I.Quotient × J.Quotient` respecting MV operations. -/
noncomputable def chineseRemainderEquiv {I J : Ideal A} (hIJ : I ⊔ J = ⊤) :
    (I ⊓ J).Quotient ≃ I.Quotient × J.Quotient :=
  Equiv.ofBijective
    (@_root_.Quotient.lift A (I.Quotient × J.Quotient) (I ⊓ J).setoid
      (fun x ↦ (I.quotientMk x, J.quotientMk x))
      fun _ _ hxy ↦ Prod.ext ((I.quotientMk_eq_iff).mpr hxy.1) ((J.quotientMk_eq_iff).mpr hxy.2))
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using quotient_induction_on with | _ x =>
      induction q₂ using quotient_induction_on with | _ y =>
      exact (quotientMk_eq_iff _).mpr ⟨(I.quotientMk_eq_iff).mp (congrArg Prod.fst hq),
        (J.quotientMk_eq_iff).mp (congrArg Prod.snd hq)⟩,
     fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨u, huI, v, hvJ, h1⟩ := mem_sup_iff.mp (hIJ ▸ mem_top (mvOne : A))
      have hneguJ : mvNeg u ∈ J :=
        J.mem_of_mvLe (by rw [mvLe_def, mvNeg_neg]; exact one_mvLe_iff.mp h1) hvJ
      induction q₁ using quotient_induction_on with | _ a =>
      induction q₂ using quotient_induction_on with | _ b =>
      refine ⟨(I ⊓ J).quotientMk (mvSup (mvInf a (mvNeg u)) (mvInf b u)), Prod.ext ?_ ?_⟩
      · have hu0 : I.quotientMk u = mvZero := I.quotientMk_eq_zero_iff.mpr huI
        have hnu1 : I.quotientMk (mvNeg u) = mvOne := by rw [quotientMk_mvNeg, hu0, ← mvOne_def]
        change I.quotientMk _ = I.quotientMk a
        rw [quotientMk_mvSup, quotientMk_mvInf, quotientMk_mvInf, hu0, hnu1, mvSup_mvInf_one_zero]
      · have hnu0 : J.quotientMk (mvNeg u) = mvZero := J.quotientMk_eq_zero_iff.mpr hneguJ
        have hu1 : J.quotientMk u = mvOne := by
          have h := congrArg mvNeg hnu0; rwa [← quotientMk_mvNeg, mvNeg_neg, ← mvOne_def] at h
        change J.quotientMk _ = J.quotientMk b
        rw [quotientMk_mvSup, quotientMk_mvInf, quotientMk_mvInf, hnu0, hu1, mvSup_comm,
          mvSup_mvInf_one_zero]⟩
section CRTLemmas
variable {I J : Ideal A} (hIJ : I ⊔ J = ⊤)
@[simp, grind =] lemma chineseRemainderEquiv_quotientMk (x : A) :
    chineseRemainderEquiv hIJ ((I ⊓ J).quotientMk x) = (I.quotientMk x, J.quotientMk x) := rfl

theorem chineseRemainderEquiv_mvZero : chineseRemainderEquiv hIJ mvZero = (mvZero, mvZero) := rfl

theorem chineseRemainderEquiv_mvNeg (q : (I ⊓ J).Quotient) :
    chineseRemainderEquiv hIJ (mvNeg q) =
      (mvNeg (chineseRemainderEquiv hIJ q).1, mvNeg (chineseRemainderEquiv hIJ q).2) := by
  induction q using quotient_induction_on with | _ x => rfl

theorem chineseRemainderEquiv_mvAdd (q₁ q₂ : (I ⊓ J).Quotient) :
    chineseRemainderEquiv hIJ (mvAdd q₁ q₂) =
      (mvAdd (chineseRemainderEquiv hIJ q₁).1 (chineseRemainderEquiv hIJ q₂).1,
       mvAdd (chineseRemainderEquiv hIJ q₁).2 (chineseRemainderEquiv hIJ q₂).2) := by
  induction q₁ using quotient_induction_on with | _ x =>
  induction q₂ using quotient_induction_on with | _ y => rfl
end CRTLemmas
end QuotientConstruction
end MVAlgebra.Ideal

namespace MVCongruence
variable {A : Type*} [MVAlgebra A]
@[simp] lemma toCongruence_toIdeal (c : MVCongruence A) : c.toIdeal.toCongruence = c :=
  ext fun x y ↦ (c.mem_iff_mvDist_mem_toIdeal x y).symm

variable (A) in
/-- Inclusion-preserving order isomorphism between MV-congruences and MV-ideals of `A`. -/
def orderIsoIdeal : MVCongruence A ≃o MVAlgebra.Ideal A where
  toFun := toIdeal
  invFun := MVAlgebra.Ideal.toCongruence
  left_inv := toCongruence_toIdeal
  right_inv := MVAlgebra.Ideal.toIdeal_toCongruence
  map_rel_iff' {c₁ c₂} := by
    change c₁.toIdeal ≤ c₂.toIdeal ↔ c₁ ≤ c₂
    refine ⟨fun h ⟨x, y⟩ hp ↦ ?_, fun h x hx ↦ h (x := (x, MVAlgebra.mvZero)) hx⟩
    rw [c₂.mem_iff_mvDist_mem_toIdeal]; exact h ((c₁.mem_iff_mvDist_mem_toIdeal x y).mp hp)

@[simp, grind =] lemma orderIsoIdeal_apply (c : MVCongruence A) :
    orderIsoIdeal A c = c.toIdeal := rfl

@[simp, grind =] lemma orderIsoIdeal_symm_apply (I : MVAlgebra.Ideal A) :
    (orderIsoIdeal A).symm I = I.toCongruence := rfl
end MVCongruence

/-! ### Prime and Maximal Ideals, Belluce Spectrum, Simplicity, and Hölder Embedding -/

namespace MVAlgebra
section PrimeAndMaximal
variable {A : Type*} [MVAlgebra A]
namespace Ideal

theorem isPrime_iff_of_mvInf_eq_zero (P : Ideal A) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvInf x y = mvZero → x ∈ P ∨ y ∈ P := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [← isPrime_idealOrderIsoPseudoMVIdeal_iff, PseudoMVIdeal.isPrime_iff_of_inf_eq_zero]
  refine and_congr ?_ (forall₂_congr fun x y ↦ by rw [mvInf_eq_toPseudoMVInf]; exact Iff.rfl)
  rw [← idealOrderIsoPseudoMVIdeal_top (A := A)]
  exact (idealOrderIsoPseudoMVIdeal A).injective.ne_iff

theorem isPrime_iff_mvSub_mem_or (P : Ideal A) :
    P.IsPrime ↔ P.IsProper ∧ ∀ x y : A, mvSub x y ∈ P ∨ mvSub y x ∈ P := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [← isPrime_idealOrderIsoPseudoMVIdeal_iff, PseudoMVIdeal.isPrime_iff_pSubL_mem_or]
  exact and_congr Iff.rfl (forall₂_congr fun x y ↦ by
    rw [mvSub_eq_toPseudoMVPSubL, mvSub_eq_toPseudoMVPSubL]; exact Iff.rfl)

theorem isMVChain_quotient_iff_isPrime (P : Ideal A) : IsMVChain P.Quotient ↔ P.IsPrime := by
  rw [isMVChain_iff, P.nontrivial_quotient_iff_isProper, P.isPrime_iff_mvSub_mem_or]
  refine and_congr_right fun _ ↦ ⟨fun htot x y ↦ ?_, fun hp q₁ q₂ ↦ ?_⟩
  · simpa only [quotientMk_mvLe_iff] using htot (P.quotientMk x) (P.quotientMk y)
  · induction q₁ using quotient_induction_on with | _ x =>
    induction q₂ using quotient_induction_on with | _ y =>
    simpa only [quotientMk_mvLe_iff] using hp x y

/-- Four-way `List.TFAE` characterization of prime MV-ideals. -/
theorem isPrime_tfae (P : Ideal A) :
    List.TFAE [P.IsPrime, P ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvInf x y = mvZero → x ∈ P ∨ y ∈ P,
      P.IsProper ∧ ∀ x y : A, mvSub x y ∈ P ∨ mvSub y x ∈ P, IsMVChain P.Quotient] := by
  tfae_have 1 ↔ 2 := P.isPrime_iff_of_mvInf_eq_zero
  tfae_have 1 ↔ 3 := P.isPrime_iff_mvSub_mem_or
  tfae_have 4 ↔ 1 := P.isMVChain_quotient_iff_isPrime; tfae_finish

/-- **Prime Ideal Separation**: for `a ∉ I`, there exists a prime ideal `P ≥ I` with `a ∉ P`. -/
theorem exists_isPrime_le_and_notMem (I : Ideal A) {a : A} (ha : a ∉ I) :
    ∃ P : Ideal A, P.IsPrime ∧ I ≤ P ∧ a ∉ P := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A; let e := idealOrderIsoPseudoMVIdeal A
  obtain ⟨Q, hQ, hIQ, haQ⟩ :=
    PseudoMVIdeal.exists_isPrime_le_and_notMem (e I) (by rwa [mem_idealOrderIsoPseudoMVIdeal])
  exact ⟨e.symm Q, by rwa [← isPrime_idealOrderIsoPseudoMVIdeal_iff, e.apply_symm_apply],
    e.le_iff_le.mp (by rwa [e.apply_symm_apply]), by rwa [mem_idealOrderIsoPseudoMVIdeal_symm]⟩

theorem sInf_isPrime_ge_eq (I : Ideal A) : sInf {P : Ideal A | P.IsPrime ∧ I ≤ P} = I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_sInf fun _ hP ↦ hP.2)
  by_contra hxI; obtain ⟨P, hP, hIP, hxP⟩ := I.exists_isPrime_le_and_notMem hxI
  exact hxP (mem_sInf.mp hx P ⟨hP, hIP⟩)

theorem sInf_isPrime_eq_bot : sInf {P : Ideal A | P.IsPrime} = (⊥ : Ideal A) := by
  simpa using sInf_isPrime_ge_eq (⊥ : Ideal A)

theorem IsMaximal.isPrime {M : Ideal A} (hM : M.IsMaximal) : M.IsPrime := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [← isPrime_idealOrderIsoPseudoMVIdeal_iff]
  exact ((isMaximal_idealOrderIsoPseudoMVIdeal_iff M).mpr hM).isPrime

theorem IsProper.exists_le_isMaximal {I : Ideal A} (hI : I.IsProper) :
    ∃ M : Ideal A, M.IsMaximal ∧ I ≤ M := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A; let e := idealOrderIsoPseudoMVIdeal A
  obtain ⟨K, hK, hIK⟩ :=
    ((isProper_idealOrderIsoPseudoMVIdeal_iff I).mpr hI).exists_le_isMaximal
  exact ⟨e.symm K, by rwa [← isMaximal_idealOrderIsoPseudoMVIdeal_iff, e.apply_symm_apply],
    e.le_iff_le.mp (by rwa [e.apply_symm_apply])⟩
end Ideal

variable (A) in
theorem exists_isMaximal_of_nontrivial [Nontrivial A] : ∃ M : Ideal A, M.IsMaximal :=
  let ⟨M, hM, _⟩ := (Ideal.isProper_bot_iff_nontrivial.mpr ‹Nontrivial A›).exists_le_isMaximal
  ⟨M, hM⟩
end PrimeAndMaximal

section BelluceSpectrum
variable {A : Type*} [MVAlgebra A]

/-- Belluce spectral open set `U(x) = {P ∈ Spec(A) | x ∉ P}`. -/
def belluceOpen (x : A) : Set {P : Ideal A // P.IsPrime} := {P | x ∉ P.val}

lemma belluceOpen_def (x : A) :
    belluceOpen x = {P : {P : Ideal A // P.IsPrime} | x ∉ P.val} := rfl

@[simp, grind =] lemma mem_belluceOpen {x : A} {P : {P : Ideal A // P.IsPrime}} :
    P ∈ belluceOpen x ↔ x ∉ P.val := Iff.rfl

@[simp] theorem belluceOpen_mvZero : belluceOpen (mvZero : A) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun P h ↦ h P.val.mvZero_mem

@[simp] theorem belluceOpen_mvOne : belluceOpen (mvOne : A) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun P ↦ P.property.isProper

theorem belluceOpen_mvInf (x y : A) : belluceOpen (mvInf x y) = belluceOpen x ∩ belluceOpen y := by
  ext P; simp only [mem_belluceOpen, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun hx ↦ h (P.val.mvInf_mem_left hx y), fun hy ↦ h (P.val.mvInf_mem_right x hy)⟩,
    fun ⟨hx, hy⟩ hxy ↦ (P.property.mem_or_mem hxy).elim hx hy⟩

theorem belluceOpen_mvSup (x y : A) : belluceOpen (mvSup x y) = belluceOpen x ∪ belluceOpen y := by
  ext P; simp only [mem_belluceOpen, Set.mem_union, Ideal.mvSup_mem_iff, not_and_or]

theorem belluceOpen_mvAdd (x y : A) : belluceOpen (mvAdd x y) = belluceOpen x ∪ belluceOpen y := by
  ext P; simp only [mem_belluceOpen, Set.mem_union, Ideal.mvAdd_mem_iff, not_and_or]

theorem belluceOpen_eq_iff_principal_eq {x y : A} :
    belluceOpen x = belluceOpen y ↔ Ideal.principal x = Ideal.principal y := by
  have hsub (a b : A) :
      belluceOpen a ⊆ belluceOpen b ↔ Ideal.principal a ≤ Ideal.principal b := by
    refine ⟨fun h ↦ ?_, fun h P ha hb ↦
      ha (Ideal.principal_le_iff.mp (h.trans (Ideal.principal_le_iff.mpr hb)))⟩
    rw [Ideal.principal_le_iff, ← Ideal.sInf_isPrime_ge_eq (Ideal.principal b), Ideal.mem_sInf]
    rintro P ⟨hP, hbP⟩; by_contra haP
    exact h (a := ⟨P, hP⟩) haP (hbP (Ideal.mem_principal_self b))
  exact ⟨fun h ↦ le_antisymm ((hsub x y).mp h.subset) ((hsub y x).mp h.symm.subset),
    fun h ↦ Set.Subset.antisymm ((hsub x y).mpr h.le) ((hsub y x).mpr h.ge)⟩
end BelluceSpectrum

section SimpleHolderAndSemisimple
variable {A : Type*} [MVAlgebra A]

/-- Standard Chang MV-algebra structure on the real unit interval `unitInterval = [0, 1]`. -/
instance instMVAlgebraUnitInterval : MVAlgebra unitInterval :=
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩; instMVAlgebraIcc (1 : ℝ)

private lemma nontrivial_unitInterval : Nontrivial unitInterval :=
  ⟨⟨(0 : unitInterval), (1 : unitInterval), fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

variable (A) in
/-- An MV-algebra `A` is *simple* if `A` is nontrivial and its only ideals are `⊥` and `⊤`. -/
def IsSimple : Prop := Nontrivial A ∧ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤

variable (A) in
@[simp, grind =] theorem isSimple_iff :
    IsSimple A ↔ Nontrivial A ∧ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤ := Iff.rfl

theorem IsSimple.nontrivial (h : IsSimple A) : Nontrivial A := h.1

theorem IsSimple.eq_bot_or_eq_top (h : IsSimple A) (I : Ideal A) : I = ⊥ ∨ I = ⊤ := h.2 I

variable (A) in
theorem isSimple_iff_isMaximal_bot : IsSimple A ↔ (⊥ : Ideal A).IsMaximal := by
  rw [isSimple_iff, Ideal.isMaximal_iff, ← Ideal.isProper_iff_ne_top,
    Ideal.isProper_bot_iff_nontrivial]
  exact and_congr_right fun _ ↦ ⟨fun hall J hJ ↦ (hall J).resolve_left hJ.ne',
    fun hmax J ↦ (eq_or_lt_of_le (bot_le : ⊥ ≤ J)).imp Eq.symm (fun h ↦ hmax h)⟩

variable (A) in
theorem isSimple_iff_isSimplePseudoMV :
    IsSimple A ↔ @IsSimplePseudoMV A (MVAlgebra.toPseudoMVAlgebra A) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [isSimple_iff_isMaximal_bot, PseudoMVAlgebra.isSimplePseudoMV_iff_isMaximal_bot,
    ← idealOrderIsoPseudoMVIdeal_bot (A := A), isMaximal_idealOrderIsoPseudoMVIdeal_iff]

variable (A) in
/-- `A` is simple if and only if `A` is an Archimedean MV-chain. -/
theorem isSimple_iff_isArchimedean_and_isChain : IsSimple A ↔ IsArchimedeanMV A ∧ IsMVChain A := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [isSimple_iff_isSimplePseudoMV, PseudoMVAlgebra.isSimplePseudoMV_iff_isArchimedean_and_isChain,
    isArchimedeanMV_iff, PseudoMVAlgebra.isArchimedeanPseudoMV_iff, isMVChain_iff,
    PseudoMVAlgebra.isPseudoMVChain_iff_nontrivial_and_le_total]
  exact and_congr (forall_congr' fun x ↦ imp_congr_left (isInfinitesimal_iff_pseudo x).symm) Iff.rfl

theorem Ideal.isSimple_quotient_iff_isMaximal (I : Ideal A) :
    IsSimple I.Quotient ↔ I.IsMaximal := by
  rw [isSimple_iff_isMaximal_bot, ← I.quotientIdealOrderIso_bot,
    I.isMaximal_quotientIdealOrderIso_iff]

theorem IsSimple.injective_of_nontrivial {B : Type*} [MVAlgebra B]
    (hA : IsSimple A) [Nontrivial B] (f : MVHom A B) : Function.Injective f := by
  rw [← Ideal.ker_eq_bot_iff_injective]
  refine (hA.eq_bot_or_eq_top (Ideal.ker f)).resolve_right fun htop ↦ ?_
  have h1 : mvOne ∈ Ideal.ker f := htop ▸ Ideal.mem_top mvOne
  rw [Ideal.mem_ker, f.map_mvOne] at h1
  exact nontrivial_iff_mvOne_ne_mvZero.mp ‹Nontrivial B› h1

open scoped UnitIntervalPseudoMV in
/-- **Hölder's Real Embedding Theorem**: every simple MV-algebra `A` admits a unique
MV-homomorphism into `unitInterval = [0, 1]`. -/
theorem IsSimple.existsUnique_unitIntervalHom (hA : IsSimple A) :
    ∃! _ : MVHom A unitInterval, True := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  have hS : IsSimplePseudoMV A := (isSimple_iff_isSimplePseudoMV A).mp hA
  let ψ := hS.realUnitIntervalHom
  refine ⟨⟨fun x ↦ UnitIntervalPseudoMV.iccEquiv (ψ x),
    Subtype.ext (congrArg UnitIntervalPseudoMV.val ψ.map_zero'),
    fun x ↦ Subtype.ext (congrArg UnitIntervalPseudoMV.val (ψ.map_pNegL' x)),
    fun x y ↦ Subtype.ext (congrArg UnitIntervalPseudoMV.val (ψ.map_add' x y))⟩,
    trivial, fun φ _ ↦ ?_⟩
  let φ' : PseudoMVHom A (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
    { toFun := fun x ↦ UnitIntervalPseudoMV.iccEquiv.symm (φ x)
      map_zero' := UnitIntervalPseudoMV.ext (congrArg Subtype.val φ.map_mvZero)
      map_add' := fun x y ↦ UnitIntervalPseudoMV.ext (congrArg Subtype.val (φ.map_mvAdd x y))
      map_pNegL' := fun x ↦ UnitIntervalPseudoMV.ext (congrArg Subtype.val (φ.map_mvNeg x))
      map_pNegR' := fun x ↦ UnitIntervalPseudoMV.ext
        ((congrArg Subtype.val (φ.map_mvNeg x)).trans (sub_eq_neg_add 1 _)) }
  ext x
  exact congrArg UnitIntervalPseudoMV.val (DFunLike.congr_fun (hS.eq_realUnitIntervalHom φ') x)

/-- Canonical unique injective Hölder homomorphism `A → unitInterval` of a simple MV-algebra. -/
noncomputable def IsSimple.unitIntervalHom (hA : IsSimple A) : MVHom A unitInterval :=
  hA.existsUnique_unitIntervalHom.choose

theorem IsSimple.eq_unitIntervalHom (hA : IsSimple A) (φ : MVHom A unitInterval) :
    φ = hA.unitIntervalHom := hA.existsUnique_unitIntervalHom.choose_spec.2 φ trivial

theorem IsSimple.unitIntervalHom_injective (hA : IsSimple A) :
    Function.Injective hA.unitIntervalHom :=
  let _ : Nontrivial unitInterval := nontrivial_unitInterval
  hA.injective_of_nontrivial hA.unitIntervalHom

theorem Ideal.IsMaximal.existsUnique_quotientUnitIntervalHom {M : Ideal A} (hM : M.IsMaximal) :
    ∃! _ : MVHom M.Quotient unitInterval, True :=
  ((M.isSimple_quotient_iff_isMaximal).mpr hM).existsUnique_unitIntervalHom

/-- Canonical Hölder embedding `M.Quotient → unitInterval` of a maximal quotient. -/
noncomputable def Ideal.IsMaximal.quotientUnitIntervalHom {M : Ideal A} (hM : M.IsMaximal) :
    MVHom M.Quotient unitInterval := ((M.isSimple_quotient_iff_isMaximal).mpr hM).unitIntervalHom

theorem Ideal.IsMaximal.quotientUnitIntervalHom_injective {M : Ideal A} (hM : M.IsMaximal) :
    Function.Injective hM.quotientUnitIntervalHom :=
  ((M.isSimple_quotient_iff_isMaximal).mpr hM).unitIntervalHom_injective

/-- Canonical MV-homomorphism `A → unitInterval` associated to a maximal ideal `M`. -/
noncomputable def Ideal.IsMaximal.unitIntervalHom {M : Ideal A} (hM : M.IsMaximal) :
    MVHom A unitInterval := hM.quotientUnitIntervalHom.comp M.quotientMkHom

@[simp] theorem Ideal.IsMaximal.ker_unitIntervalHom {M : Ideal A} (hM : M.IsMaximal) :
    Ideal.ker hM.unitIntervalHom = M := by
  ext x; rw [Ideal.mem_ker, unitIntervalHom, MVHom.comp_apply, Ideal.quotientMkHom_apply,
    ← hM.quotientUnitIntervalHom.map_mvZero, hM.quotientUnitIntervalHom_injective.eq_iff,
    M.quotientMk_eq_zero_iff]

private lemma coe_mvNSMul_unitInterval (n : ℕ) (x : unitInterval) :
    ((mvNSMul n x : unitInterval) : ℝ) = min (n * (x : ℝ)) 1 := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  induction n with
  | zero => simp [coe_mvZero_icc]
  | succ n ih =>
    rw [mvNSMul_succ, coe_mvAdd_icc, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases le_total ((n : ℝ) * (x : ℝ)) 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (le_add_of_nonneg_right x.property.1),
        min_eq_right (h.trans (le_add_of_nonneg_right x.property.1))]

/-- The kernel of any MV-homomorphism `φ : MVHom A unitInterval` is a maximal ideal of `A`. -/
theorem isMaximal_ker_unitIntervalHom (φ : MVHom A unitInterval) : (Ideal.ker φ).IsMaximal := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  refine ⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩
  · have h1 : mvOne ∈ Ideal.ker φ := htop ▸ Ideal.mem_top mvOne
    rw [Ideal.mem_ker, φ.map_mvOne] at h1
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [coe_mvOne_icc, coe_mvZero_icc] using congrArg Subtype.val h1)
  · rw [Ideal.eq_top_iff_mvOne_mem]
    obtain ⟨a, haJ, haK⟩ : ∃ a ∈ J, a ∉ Ideal.ker φ := by
      by_contra hall; push Not at hall; exact hJ.not_ge hall
    rw [Ideal.mem_ker] at haK
    have hpos : (0 : ℝ) < (φ a : ℝ) :=
        lt_of_le_of_ne (φ a).property.1 fun h0 ↦ haK (Subtype.ext h0.symm)
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℝ) / (φ a : ℝ))
    have hmul : (1 : ℝ) ≤ (n : ℝ) * (φ a : ℝ) := by
      have h' := mul_le_mul_of_nonneg_right hn.le hpos.le; rwa [div_mul_cancel₀ 1 hpos.ne'] at h'
    have hnsmul_one : φ (mvNSMul n a) = mvOne := (map_mvNSMul φ n a).trans (Subtype.ext
      (by rw [coe_mvNSMul_unitInterval, coe_mvOne_icc, min_eq_right hmul]))
    have hneg_mem : mvNeg (mvNSMul n a) ∈ Ideal.ker φ := by
      rw [Ideal.mem_ker, φ.map_mvNeg, hnsmul_one, mvNeg_one]
    exact (mvAdd_mvNeg_self (mvNSMul n a)) ▸ J.mvAdd_mem (J.mvNSMul_mem haJ n) (hJ.le hneg_mem)

variable (A) in
/-- Canonical bijection `{M : Ideal A // M.IsMaximal} ≃ MVHom A unitInterval`. -/
noncomputable def maximalIdealEquivUnitIntervalHom :
    {M : Ideal A // M.IsMaximal} ≃ MVHom A unitInterval where
  toFun M := M.property.unitIntervalHom
  invFun φ := ⟨Ideal.ker φ, isMaximal_ker_unitIntervalHom φ⟩
  left_inv M := Subtype.ext M.property.ker_unitIntervalHom
  right_inv φ := by
    have hM := isMaximal_ker_unitIntervalHom φ
    have hq : (Ideal.ker φ).quotientLift φ le_rfl = hM.quotientUnitIntervalHom :=
      ((Ideal.ker φ).isSimple_quotient_iff_isMaximal.mpr hM).eq_unitIntervalHom _
    exact (congrArg (fun g ↦ g.comp (Ideal.ker φ).quotientMkHom) hq.symm).trans
      (Ideal.quotientLift_comp_quotientMkHom (Ideal.ker φ) φ le_rfl)

@[simp, grind =] lemma maximalIdealEquivUnitIntervalHom_apply (M : {M : Ideal A // M.IsMaximal}) :
    maximalIdealEquivUnitIntervalHom A M = M.property.unitIntervalHom := rfl

@[simp, grind =] lemma coe_maximalIdealEquivUnitIntervalHom_symm_apply (φ : MVHom A unitInterval) :
    ((maximalIdealEquivUnitIntervalHom A).symm φ : Ideal A) = Ideal.ker φ := rfl

/-- **Radical–Infinitesimal Identity**: `x ∈ radical A` if and only if `x` is infinitesimal. -/
theorem mem_radical_iff_isInfinitesimal {x : A} : x ∈ radical A ↔ IsInfinitesimal x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg]; intro n; by_contra hnot
    have hne : mvSub (mvNSMul n x) (mvNeg x) ≠ mvZero :=
      fun h0 ↦ hnot (mvLe_iff_mvSub_eq_zero.mpr h0)
    obtain ⟨P, hP, _, hnotP⟩ :=
      Ideal.exists_isPrime_le_and_notMem (⊥ : Ideal A) (by rwa [Ideal.mem_bot])
    obtain ⟨M, hM, hPM⟩ := hP.isProper.exists_le_isMaximal
    have hrev : mvSub (mvNeg x) (mvNSMul n x) ∈ P :=
      ((P.isPrime_iff_mvSub_mem_or.mp hP).2 (mvNSMul n x) (mvNeg x)).resolve_left hnotP
    have hxM : x ∈ M := (mem_radical.mp hx) M hM
    have hnegM : mvNeg x ∈ M := (mvSub_mvAdd_mvInf (mvNeg x) (mvNSMul n x)) ▸
      M.mvAdd_mem (hPM hrev) (M.mvInf_mem_right (mvNeg x) (M.mvNSMul_mem hxM n))
    exact hM.isProper ((mvAdd_mvNeg_self x) ▸ M.mvAdd_mem hxM hnegM)
  · rw [mem_radical]; intro M hM
    have hArch : IsArchimedeanMV M.Quotient :=
      ((isSimple_iff_isArchimedean_and_isChain M.Quotient).mp
        ((M.isSimple_quotient_iff_isMaximal).mpr hM)).1
    have hqinf : IsInfinitesimal (M.quotientMk x) := by
      rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hx ⊢
      intro n; rw [← M.quotientMk_mvNSMul, ← M.quotientMk_mvNeg]
      exact M.quotientMkHom.map_mvLe (hx n)
    exact M.quotientMk_eq_zero_iff.mp (hArch hqinf)

variable (A) in
/-- **Chang–Belluce Semisimplicity Criterion**: `A` is semisimple iff `A` is Archimedean. -/
theorem isSemisimple_iff_isArchimedeanMV : IsSemisimple A ↔ IsArchimedeanMV A := by
  rw [isSemisimple_iff, isArchimedeanMV_iff]
  exact ⟨fun h x hx ↦ Ideal.mem_bot.mp (h ▸ mem_radical_iff_isInfinitesimal.mpr hx),
    fun h ↦ le_antisymm
      (fun x hx ↦ Ideal.mem_bot.mp (h (mem_radical_iff_isInfinitesimal.mp hx))) bot_le⟩

/-- Canonical evaluation map `A → ({M : Ideal A // M.IsMaximal} → unitInterval)`. -/
noncomputable def maximalUnitIntervalEval (x : A) (M : {M : Ideal A // M.IsMaximal}) :
    unitInterval := M.property.unitIntervalHom x

/-- **Chang–Belluce Subdirect Embedding**: for every semisimple MV-algebra `A`,
`maximalUnitIntervalEval` into `{M : Ideal A // M.IsMaximal} → unitInterval` is injective. -/
theorem maximalUnitIntervalEval_injective_of_isSemisimple (hss : IsSemisimple A) :
    Function.Injective (maximalUnitIntervalEval (A := A)) := by
  intro x y hxy; rw [← mvDist_eq_zero_iff, ← Ideal.mem_bot, ← hss, mem_radical]; intro M hM
  have heq : hM.unitIntervalHom x = hM.unitIntervalHom y := congrFun hxy ⟨M, hM⟩
  rw [← hM.ker_unitIntervalHom, Ideal.mem_ker, mvDist_def,
    hM.unitIntervalHom.map_mvAdd, hM.unitIntervalHom.map_mvSub, hM.unitIntervalHom.map_mvSub,
    heq, mvSub_self, mvAdd_zero]
end SimpleHolderAndSemisimple
end MVAlgebra
