module

public import PaperLib.RingTheory.BigCohenMacaulay.PerfectoidTower
public import PaperLib.RingTheory.BigCohenMacaulay.PrismLimit
public import PaperLib.RingTheory.Perfectoid.Untilt

/-!
# André's Lemma via Bhatt–Scholze Prismatic `δ`-Rings

This module proves André's Lemma in the form needed for the Direct Summand Theorem:
for every nontrivial `p`-torsion-free integral perfectoid ring `A` and every element `g ∈ A`,
there exists a nontrivial `p`-torsion-free integral perfectoid `A`-algebra `A'` that is
`p`-completely faithfully flat over `A` (`A' ⧸ (p ^ N)` faithfully flat over `A ⧸ (p ^ N)` for
every `N`), has functorial tilting `PreTilt A p →+* PreTilt A' p`, and contains a lift
`g_tilt : PreTilt A' p` with `g_tilt.untilt = algebraMap A A' g`.

We also export the general perfectoid-extension builder `exists_perfectoid_of_prismBase`,
which upgrades any `PreTilt A p`-algebra `B` of characteristic `p` with `ξ₀`-regularity and
faithfully flat mod-`ξ₀` fiber into a `p`-completely faithfully flat integral perfectoid
extension `A'` of `A`. This builder is reused verbatim for monic polynomial splitting.

## Main declarations

- `DirectSummand.isSMulRegular_coeff_zero_of_ker_fontaineTheta`: regularity of `ξ.coeff 0` in
  `PreTilt A p`.
- `DirectSummand.faithfullyFlat_of_ringEquiv`: transport of faithful flatness along ring
  equivalences.
- `DirectSummand.faithfullyFlat_of_free_nonempty`: faithful flatness of a free algebra with
  nonempty basis.
- `DirectSummand.exists_perfectoid_of_prismBase`: general perfection-completion-untilt builder
  from a mod-`ξ₀` faithfully flat characteristic-`p` algebra.
- `DirectSummand.exists_perfectoid_roots_of_mem`: André's Lemma with `p`-completely faithfully
  flat integral perfectoid extension.
-/

public section

open Ideal MvPolynomial
open scoped nonZeroDivisors DeltaRing

universe u

namespace DirectSummand

/-! ### Section 6: Helpers and Prismatic Perfectoid Extension Builder -/

section AndreLemmaMain

variable {p : ℕ} [Fact p.Prime]

/-- For a `p`-torsion-free integral perfectoid ring `A` with `¬IsUnit (p : A)` and generator `ξ`
of `ker θ_A`, the zeroth coordinate `ξ.coeff 0` is a nonzerodivisor in `PreTilt A p`. -/
lemma isSMulRegular_coeff_zero_of_ker_fontaineTheta {A : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ}) :
    IsSMulRegular (PreTilt A p) (ξ.coeff 0) := by
  let S₀ := PreTilt A p
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta A p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hξ₀_untilt : (ξ.coeff 0).untilt =
      -(WittVector.fontaineTheta A p (u : WittVector p S₀)) * (p : A) := by
    have h1 := congrArg (WittVector.fontaineTheta A p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h1
    linear_combination -h1
  have huA : IsUnit (-(WittVector.fontaineTheta A p (u : WittVector p S₀))) :=
    (u.isUnit.map (WittVector.fontaineTheta A p)).neg
  intro x y hxy
  have h0 : ξ.coeff 0 * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    simpa only [smul_eq_mul] using hxy
  suffices x - y = 0 from sub_eq_zero.mp this
  let s : S₀ := x - y
  have hiter : ∀ n : ℕ, ξ.coeff 0 * ((_root_.frobeniusEquiv S₀ p).symm^[n] s) = 0 := by
    intro n
    induction n with
    | zero => simpa only [Function.iterate_zero_apply] using h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set t : S₀ :=
        (_root_.frobeniusEquiv S₀ p).symm ((_root_.frobeniusEquiv S₀ p).symm^[n] s)
      have htp : t ^ p = (_root_.frobeniusEquiv S₀ p).symm^[n] s :=
        frobeniusEquiv_symm_pow_p S₀ p _
      have hpow : (ξ.coeff 0 * t) ^ p = 0 := by
        rw [mul_pow, htp]
        have hpos : 1 ≤ p := (Fact.out : p.Prime).pos
        have hξp : ξ.coeff 0 ^ p = ξ.coeff 0 ^ (p - 1) * ξ.coeff 0 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [hξp, mul_assoc, ih, mul_zero]
      exact injective_frobenius S₀ p (by rw [frobenius_def, frobenius_def, hpow,
        zero_pow (Fact.out : p.Prime).ne_zero])
  have huntilt_zero : (0 : S₀).untilt = 0 := by
    rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
  ext n
  have huntilt0 : ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 := by
    have hmul : (ξ.coeff 0).untilt * ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 := by
      rw [← map_mul, hiter n, huntilt_zero]
    rw [hξ₀_untilt, mul_assoc] at hmul
    have hp0 : (p : A) * ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 :=
      huA.mul_right_eq_zero.mp hmul
    exact hAp (by simpa only [smul_eq_mul, mul_zero] using hp0)
  have hcoeff : PreTilt.coeff n s = Ideal.Quotient.mk (Ideal.span {(p : A)})
      ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt := by
    have h1 : PreTilt.coeff 0 ((_root_.frobeniusEquiv S₀ p).symm^[n] s) =
        Ideal.Quotient.mk (Ideal.span {(p : A)})
          ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt :=
      (PreTilt.mk_untilt_eq_coeff_zero _).symm
    rw [← h1]
    exact (PreTilt.coeff_zero_iterate_frobeniusEquiv_symm s n).symm
  change PreTilt.coeff n s = PreTilt.coeff n 0
  rw [hcoeff, huntilt0, map_zero, map_zero]

/-- Transport `Module.FaithfullyFlat` across commuting ring equivalences `eR : R ≃+* R'` and
`eS : S ≃+* S'`. -/
lemma faithfullyFlat_of_ringEquiv {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
    (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r : R, eS (algebraMap R S r) = algebraMap R' S' (eR r))
    (hff : Module.FaithfullyFlat R S) :
    Module.FaithfullyFlat R' S' := by
  let _ : Algebra R S' := (eS.toRingHom.comp (algebraMap R S)).toAlgebra
  have hflat_R : Module.Flat R S' := by
    let eLin : S ≃ₗ[R] S' :=
      { eS with
        map_smul' := fun r s ↦ by
          rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
          exact map_mul eS _ _ }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hflat_R' : Module.Flat R' S' := by
    refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
    have hrx' : ∑ i : Fin l, (eR.symm (r i)) • x i = 0 := by
      have hsmul : ∀ i, (eR.symm (r i)) • x i = r i • x i := fun i ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        congr 1
        change eS (algebraMap R S (eR.symm (r i))) = algebraMap R' S' (r i)
        rw [hcomm, eR.apply_symm_apply]
      simpa only [hsmul] using hrx
    obtain ⟨m, a, z, hxz, hraz⟩ := (Module.Flat.iff_forall_isTrivialRelation.mp hflat_R) hrx'
    refine ⟨m, fun i j ↦ eR (a i j), z, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hxz i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change eS (algebraMap R S (a i j)) = algebraMap R' S' (eR (a i j))
      exact hcomm (a i j)
    · apply eR.symm.injective
      rw [map_sum, map_zero]
      simpa only [map_mul, eR.symm_apply_apply] using hraz j
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R' S').mpr
    ⟨hflat_R', fun I' hI' hI'T ↦ ?_⟩
  let I : Ideal R := I'.map eR.symm.toRingHom
  have hI_ne : I ≠ ⊤ := fun htop ↦ hI' <| by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    obtain ⟨x, hxI', hx1⟩ := (Ideal.mem_map_iff_of_surjective _ eR.symm.surjective).mp htop
    have hx1' : x = 1 := eR.symm.injective (hx1.trans (map_one eR.symm).symm)
    rwa [← hx1']
  have h1' : (1 : S') ∈ I' • (⊤ : Submodule R' S') := by rw [hI'T]; trivial
  have h1S : (1 : S) ∈ I • (⊤ : Submodule R S) := by
    have hmap : eS.symm 1 ∈ I • (⊤ : Submodule R S) := by
      refine Submodule.smul_induction_on (p := fun z ↦ eS.symm z ∈ I • (⊤ : Submodule R S))
        h1' (fun r' hr' z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm_symm : eS.symm (algebraMap R' S' r') = algebraMap R S (eR.symm r') := by
        apply eS.injective
        rw [eS.apply_symm_apply, hcomm, eR.apply_symm_apply]
      rw [Algebra.smul_def r' z, map_mul, hcomm_symm, ← Algebra.smul_def (eR.symm r') (eS.symm z)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr') trivial
    simpa only [map_one] using hmap
  have hIT : I • (⊤ : Submodule R S) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hmul : ∀ w ∈ I • (⊤ : Submodule R S), s * w ∈ I • (⊤ : Submodule R S) := by
      intro w hw
      refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
        (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (s * u)]
      exact Submodule.smul_mem_smul hr trivial
    simpa only [mul_one] using hmul 1 h1S
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp hff).2 I hI_ne hIT

/-- Any `R`-algebra `S` that is linearly isomorphic to `ι →₀ R` with nonempty `ι` is faithfully
flat over `R`. -/
lemma faithfullyFlat_of_free_nonempty {R S : Type u} {ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Nonempty ι] (e : (ι →₀ R) ≃ₗ[R] S) :
    Module.FaithfullyFlat R S := by
  have hfree : Module.Free R S := Module.Free.of_equiv e
  have hflat : Module.Flat R S := inferInstance
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mpr ⟨hflat, fun I hI hIT ↦ ?_⟩
  have hcoord : ∀ c ∈ I • (⊤ : Submodule R (ι →₀ R)), ∀ i : ι, c i ∈ I := by
    intro c hc
    refine Submodule.smul_induction_on hc (fun r hr z _ i ↦ ?_)
      (fun c₁ c₂ h₁ h₂ i ↦ I.add_mem (h₁ i) (h₂ i))
    rw [smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  have hfree_top : I • (⊤ : Submodule R (ι →₀ R)) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hec : e c ∈ I • (⊤ : Submodule R S) := by rw [hIT]; trivial
    have hmap : e.symm (e c) ∈ I • (⊤ : Submodule R (ι →₀ R)) :=
      Submodule.smul_induction_on
        (p := fun y ↦ e.symm y ∈ I • (⊤ : Submodule R (ι →₀ R))) hec
        (fun r hr z _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul hr trivial)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    simpa only [LinearEquiv.symm_apply_apply] using hmap
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h1I : (1 : R) ∈ I := by
    have hs : Finsupp.single i0 (1 : R) ∈ I • (⊤ : Submodule R (ι →₀ R)) := by
      rw [hfree_top]; trivial
    simpa only [Finsupp.single_eq_same] using hcoord _ hs i0
  exact hI ((Ideal.eq_top_iff_one I).mpr h1I)

/-- Stage 1+2 of the prismatic perfectoid builder: form the completed colimit perfection `S` of a
characteristic-`p` `S₀`-algebra `B` with `ξ₀`-regularity and faithfully flat mod-`ξ₀` fiber. -/
private theorem exists_perfect_complete_of_prismBase {S₀ B : Type u} [CommRing S₀] [CharP S₀ p]
    [PerfectRing S₀ p] [CommRing B] [CharP B p] [Algebra S₀ B] {ξ₀ : S₀}
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ₀}))
    (hξ₀_reg : IsSMulRegular S₀ ξ₀)
    (hB_reg : IsSMulRegular B (algebraMap S₀ B ξ₀))
    (hB_ff1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
      (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Nontrivial S) (_ : CharP S p) (_ : PerfectRing S p)
      (toS : B →+* S),
      let ι_S : S₀ →+* S := toS.comp (algebraMap S₀ B)
      let _ : Algebra S₀ S := ι_S.toAlgebra
      IsSMulRegular S (ι_S ξ₀) ∧
      IsAdicComplete (Ideal.span {ι_S ξ₀}) S ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
        (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) := by
  let ι_B : S₀ →+* B := algebraMap S₀ B
  have hB_ff_all : ∀ N : ℕ, Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀ ^ N})
      (B ⧸ (Ideal.span {ξ₀ ^ N}).map ι_B) :=
    faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one hξ₀_reg hB_reg hB_ff1
  let S₁ := ColimPerf p B
  let t₁ : S₁ := colimPerfOf (p := p) 0 (ι_B ξ₀)
  have hS₁_reg : IsSMulRegular S₁ t₁ := colimPerf_regular (p := p) hB_reg
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  let G (n : ℕ) := B ⧸ Ideal.span {ι_B ξ₀ ^ (p ^ n)}
  let frobS₀Pow (n : ℕ) : S₀ ≃+* S₀ :=
    (_root_.frobeniusEquiv S₀ p).trans^[n] (RingEquiv.refl S₀)
  have hfrobS₀Pow_apply : ∀ (n : ℕ) (s : S₀), frobS₀Pow n s = s ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro s; simp [frobS₀Pow]
    | succ n ih =>
      intro s
      have hstep : frobS₀Pow (n + 1) s = frobS₀Pow n (s ^ p) := by
        simp [frobS₀Pow, Function.iterate_succ_apply', frobenius_def]
      rw [hstep, ih, ← pow_mul, mul_comm, ← pow_succ]
  let algR₀G (n : ℕ) : Algebra R₀ (G n) :=
    (Ideal.Quotient.lift (Ideal.span {ξ₀})
      ((Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})).comp
        (ι_B.comp (frobS₀Pow n).toRingHom))
      fun s hs ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})
          (ι_B (frobS₀Pow n (ξ₀ * c))) = 0
        rw [hfrobS₀Pow_apply, mul_pow, map_mul, map_pow, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
            ι_B ξ₀ ^ p ^ n ∈ Ideal.span {ι_B ξ₀ ^ p ^ n}), zero_mul]).toAlgebra
  have hG_trans_well (i j : ℕ) (hij : i ≤ j) :
      ∀ b ∈ Ideal.span {ι_B ξ₀ ^ (p ^ i)},
        Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
          (frobTrans (p := p) i j hij b) = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [frobTrans_apply, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hij]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let fG (i j : ℕ) (hij : i ≤ j) : G i →ₐ[R₀] G j :=
    let _ := algR₀G i; let _ := algR₀G j
    AlgHom.mk' (Ideal.Quotient.lift (Ideal.span {ι_B ξ₀ ^ (p ^ i)})
      ((Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})).comp (frobTrans (p := p) i j hij))
      (hG_trans_well i j hij)) fun r₀ x ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
            (frobTrans (p := p) i j hij (ι_B (frobS₀Pow i s) * b)) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
            (ι_B (frobS₀Pow j s)) *
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)}) (frobTrans (p := p) i j hij b)
        rw [map_mul, map_mul, frobTrans_apply, hfrobS₀Pow_apply, hfrobS₀Pow_apply]
        have hs : ι_B (s ^ p ^ i) ^ p ^ (j - i) = ι_B (s ^ p ^ j) := by
          rw [← map_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hij]
        rw [hs]
  have hDirG : DirectedSystem G (fun i j h ↦ fG i j h) :=
    { map_self := fun i x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)})
            (frobTrans (p := p) i i le_rfl b) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b
        rw [frobTrans_apply, Nat.sub_self, pow_zero, pow_one]
      map_map := fun k j i hij hjk x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ k)})
            (frobTrans (p := p) j k hjk (frobTrans (p := p) i j hij b)) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ k)})
            (frobTrans (p := p) i k (hij.trans hjk) b)
        rw [frobTrans_apply, frobTrans_apply, frobTrans_apply, ← pow_mul, ← pow_add, add_comm,
          Nat.sub_add_sub_cancel hjk hij] }
  have hG_ff (n : ℕ) : let _ := algR₀G n; Module.FaithfullyFlat R₀ (G n) := by
    let _ := algR₀G n
    let eR : (S₀ ⧸ Ideal.span {ξ₀ ^ (p ^ n)}) ≃+* R₀ :=
      (Ideal.quotientEquiv (Ideal.span {ξ₀}) (Ideal.span {ξ₀ ^ (p ^ n)}) (frobS₀Pow n) (by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {ξ₀ ^ (p ^ n)} = Ideal.span {frobS₀Pow n ξ₀}
        rw [hfrobS₀Pow_apply])).symm
    let eS : (B ⧸ (Ideal.span {ξ₀ ^ (p ^ n)}).map ι_B) ≃+* G n :=
      Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton, map_pow])
    refine faithfullyFlat_of_ringEquiv eR eS (fun r ↦ ?_) (hB_ff_all (p ^ n))
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, rfl⟩ := (frobS₀Pow n).surjective s'
    have heR : eR (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (p ^ n)}) (frobS₀Pow n s)) =
        Ideal.Quotient.mk (Ideal.span {ξ₀}) s := by
      apply eR.symm.injective
      rw [eR.symm_apply_apply]
      rfl
    rw [heR]
    rfl
  have hG_flat (n : ℕ) : let _ := algR₀G n; Module.Flat R₀ (G n) := (hG_ff n).toFlat
  let D := Ring.DirectLimit G (fun i j h ↦ (fG i j h).toRingHom)
  let _ : Algebra R₀ D := ringDirectLimitAlgebra G fG
  have hD_flat : Module.Flat R₀ D := flat_ringDirectLimit G fG
  have hD_ff : Module.FaithfullyFlat R₀ D := by
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ D).mpr
      ⟨hD_flat, fun I hI hIT ↦ ?_⟩
    have h1 : (1 : D) ∈ I • (⊤ : Submodule R₀ D) := by rw [hIT]; trivial
    have hex : ∃ (l : ℕ) (r : Fin l → R₀) (x : Fin l → D),
        (∀ a, r a ∈ I) ∧ (1 : D) = ∑ a : Fin l, r a • x a := by
      refine Submodule.smul_induction_on h1 ?_ ?_
      · intro r hr x _
        exact ⟨1, fun _ ↦ r, fun _ ↦ x, fun _ ↦ hr, by simp⟩
      · rintro _ _ ⟨l₁, r₁, x₁, hr₁, h₁⟩ ⟨l₂, r₂, x₂, hr₂, h₂⟩
        refine ⟨l₁ + l₂, Fin.append r₁ r₂, Fin.append x₁ x₂, fun a ↦ ?_, ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
          · simpa using hr₁ i
          · simpa using hr₂ j
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, ← h₁, ← h₂]
    obtain ⟨l, r, x, hr, h1_eq⟩ := hex
    obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G fG x
    have hzero : Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) i
        (1 - ∑ a : Fin l, let _ := algR₀G i; r a • y a) = 0 := by
      rw [map_sub, map_one, map_sum]
      simp_rw [ringDirectLimit_of_smul G fG i, hy, ← h1_eq, sub_self]
    obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
    let _ := algR₀G j
    have h1_Gj : (1 : G j) ∈ I • (⊤ : Submodule R₀ (G j)) := by
      have hj' : (1 : G j) = ∑ a : Fin l, r a • fG i j hij (y a) := by
        have : fG i j hij (1 - ∑ a : Fin l, let _ := algR₀G i; r a • y a) = 0 := hj
        rw [map_sub, map_one, map_sum] at this
        simp_rw [map_smul] at this
        exact sub_eq_zero.mp this
      rw [hj']
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem_smul (hr a) trivial
    have hGj_top : I • (⊤ : Submodule R₀ (G j)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hmul_mem : ∀ w ∈ I • (⊤ : Submodule R₀ (G j)),
          z * w ∈ I • (⊤ : Submodule R₀ (G j)) := by
        intro w hw
        refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
          (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (z * u)]
        exact Submodule.smul_mem_smul hr trivial
      simpa only [mul_one] using hmul_mem 1 h1_Gj
    exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ (G j)).mp (hG_ff j)).2 I hI hGj_top
  -- Identify `S₁ ⧸ Ideal.span {t₁} ≃+* D`
  let S₁ToD : S₁ →+* D :=
    Ring.DirectLimit.lift (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) D
      (fun n ↦ (Ring.DirectLimit.of G (fun i j h ↦ (fG i j h).toRingHom) n).comp
        (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})))
      fun i j hij b ↦ by
        change Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) j
            ((fG i j hij) (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b)) =
          Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) i
            (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b)
        exact Ring.DirectLimit.of_f (G := G) (f := fun a b h ↦ (fG a b h).toRingHom) hij _
  let qS₁ToD : S₁ ⧸ Ideal.span {t₁} →+* D :=
    Ideal.Quotient.lift (Ideal.span {t₁}) S₁ToD fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul]
      have ht0 : S₁ToD t₁ = 0 := by
        have h1 : S₁ToD (colimPerfOf (p := p) 0 (ι_B ξ₀)) =
            Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) 0
              (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B ξ₀)) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        have hmk0 : Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B ξ₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (by rw [pow_zero, pow_one]; exact Ideal.subset_span rfl)
        change S₁ToD (colimPerfOf (p := p) 0 (ι_B ξ₀)) = 0
        rw [h1, hmk0, map_zero]
      rw [ht0, zero_mul]
  let DToqS₁ : D →+* S₁ ⧸ Ideal.span {t₁} :=
    Ring.DirectLimit.lift G (fun i j h ↦ (fG i j h).toRingHom) (S₁ ⧸ Ideal.span {t₁})
      (fun n ↦ Ideal.Quotient.lift (Ideal.span {ι_B ξ₀ ^ (p ^ n)})
        ((Ideal.Quotient.mk (Ideal.span {t₁})).comp (colimPerfOf (p := p) n))
        fun b hb ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
          rw [RingHom.comp_apply, map_mul, map_mul]
          have ht_n : colimPerfOf (p := p) n (ι_B ξ₀ ^ (p ^ n)) = t₁ := by
            have := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
              (f := fun a b h ↦ frobTrans (p := p) a b h) (Nat.zero_le n) (ι_B ξ₀)
            rw [frobTrans_apply, Nat.sub_zero] at this
            exact this
          rw [ht_n, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul])
      fun i j hij x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) j
            (frobTrans (p := p) i j hij b)) =
          Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) i b)
        congr 1
        exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun a b h ↦ frobTrans (p := p) a b h) hij b
  let eS₁D : S₁ ⧸ Ideal.span {t₁} ≃+* D :=
    RingEquiv.ofRingHom qS₁ToD DToqS₁
      (RingHom.ext fun x ↦ by
        obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change qS₁ToD (DToqS₁ (Ring.DirectLimit.of G _ n (Ideal.Quotient.mk _ b))) = _
        have h1 : DToqS₁ (Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) n
            (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)}) b)) =
            Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) n b) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        rw [h1]
        change S₁ToD (colimPerfOf (p := p) n b) = _
        exact Ring.DirectLimit.lift_of _ _ _ _ _)
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
        obtain ⟨n, b, rfl⟩ := Ring.DirectLimit.exists_of x
        change DToqS₁ (S₁ToD (colimPerfOf (p := p) n b)) = _
        have h1 : S₁ToD (colimPerfOf (p := p) n b) =
            Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) n (Ideal.Quotient.mk _ b) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        rw [h1]
        exact Ring.DirectLimit.lift_of _ _ _ _ _))
  have hD_nt : Nontrivial D := by
    rcases subsingleton_or_nontrivial D with hsub | hnt
    · exfalso
      have hne :=
        ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ D).mp hD_ff).2 ⊥ bot_ne_top
      exact hne (Subsingleton.elim _ _)
    · exact hnt
  have hS₁_mod_nt : Nontrivial (S₁ ⧸ Ideal.span {t₁}) := eS₁D.toEquiv.nontrivial
  have hS₁_nt : Nontrivial S₁ := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S₁ ⧸ Ideal.span {t₁})
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  obtain ⟨hS₁_charP, hS₁_perf⟩ := colimPerf_perfectRing (p := p) (B := B)
  -- Stage 2: `t₁`-adic completion `S := principalCompletion t₁`
  let S := principalCompletion t₁
  let tS : S := toPrincipalCompletion t₁ t₁
  let toS : B →+* S := (toPrincipalCompletion t₁).comp (colimPerfOf (p := p) 0)
  let _ : Algebra S₀ S := (toS.comp ι_B).toAlgebra
  have hι_S_ξ₀ : algebraMap S₀ S ξ₀ = tS := rfl
  obtain ⟨hS_nt, hS_charP, hS_perf, hS_reg, hS_comp, hS_proj⟩ :=
    principalCompletion_properties (p := p) hS₁_reg
  have heq1 : Ideal.span {t₁ ^ 1} = Ideal.span {t₁} := by rw [pow_one]
  have heqS1 : Ideal.span {tS ^ 1} = (Ideal.span {ξ₀}).map (algebraMap S₀ S) := by
    rw [pow_one, Ideal.map_span, Set.image_singleton, hι_S_ξ₀]
  let eSD : (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) ≃+* D :=
    ((Ideal.quotEquivOfEq heqS1.symm).trans
      ((Ideal.quotEquivOfEq (hS_proj 1).2.symm).trans
        (RingHom.quotientKerEquivOfSurjective (hS_proj 1).1))).trans
      ((Ideal.quotEquivOfEq heq1).trans eS₁D)
  have hS_ff : Module.FaithfullyFlat R₀ (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) := by
    refine faithfullyFlat_of_ringEquiv (RingEquiv.refl R₀) eSD.symm (fun r₀ ↦ ?_) hD_ff
    apply eSD.injective
    rw [eSD.apply_symm_apply]
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
    change algebraMap R₀ D (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) =
      eSD (Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ S)) (algebraMap S₀ S s))
    have hR : eSD (Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ S))
        (algebraMap S₀ S s)) =
        Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) 0
          (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B s)) := by
      change eS₁D (Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) 0 (ι_B s))) = _
      change S₁ToD (colimPerfOf (p := p) 0 (ι_B s)) = _
      exact Ring.DirectLimit.lift_of _ _ _ _ _
    rw [hR]
    exact (ringDirectLimit_of_algebraMap G fG 0 (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)).symm
  exact ⟨S, inferInstance, hS_nt, hS_charP, hS_perf, toS, hS_reg, hS_comp, hS_ff⟩

/-- Stage 3 of the prismatic perfectoid builder: untilt an abstract perfect complete
`PreTilt A p`-algebra `S` into a `p`-completely faithfully flat integral perfectoid `A`-algebra
`A' := W(S) ⧸ (ξ')`. -/
private theorem exists_perfectoid_of_perfect_complete {A S : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ})
    [CommRing S] [Nontrivial S] [CharP S p] [PerfectRing S p] [Algebra (PreTilt A p) S]
    (hS_reg : IsSMulRegular S (algebraMap (PreTilt A p) S (ξ.coeff 0)))
    (hS_comp : IsAdicComplete (Ideal.span {algebraMap (PreTilt A p) S (ξ.coeff 0)}) S)
    (hS_ff : Module.FaithfullyFlat (PreTilt A p ⧸ Ideal.span {ξ.coeff 0})
      (S ⧸ (Ideal.span {ξ.coeff 0}).map (algebraMap (PreTilt A p) S))) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A'))
      (mkS : WittVector p S →+* A') (τ : S ≃+* PreTilt A' p),
      IsSMulRegular A' (p : A') ∧
      mkS (WittVector.map (algebraMap (PreTilt A p) S) ξ) = 0 ∧
      (∀ w : WittVector p (PreTilt A p),
        mkS (WittVector.map (algebraMap (PreTilt A p) S) w) =
          algebraMap A A' (WittVector.fontaineTheta A p w)) ∧
      (∀ s : S, (τ s).untilt = mkS (WittVector.teichmuller p s)) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'))) := by
  let S₀ := PreTilt A p
  let ξ₀ : S₀ := ξ.coeff 0
  let ι_S : S₀ →+* S := algebraMap S₀ S
  let tS : S := ι_S ξ₀
  obtain ⟨_, hξ_dist, eA, heA_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  let ξ' : WittVector p S := WittVector.map ι_S ξ
  have hξ'_coeff0 : ξ'.coeff 0 = tS := WittVector.map_coeff ι_S ξ 0
  have hξ'_dist : ξ'.IsDistinguished := by
    rw [WittVector.isDistinguished_iff, WittVector.map_coeff]
    exact (WittVector.isDistinguished_iff.mp hξ_dist).map ι_S
  have hξ'_rad : ξ'.coeff 0 ∈ (Ideal.span {tS}).radical := by
    rw [hξ'_coeff0]; exact Ideal.le_radical (Ideal.subset_span rfl)
  let A' := WittVector p S ⧸ Ideal.span {ξ'}
  have : IsAdicComplete (Ideal.span {ξ'.coeff 0}) S := hξ'_coeff0.symm ▸ hS_comp
  have hA'_perf : TauCeti.Perfectoid.IsIntegralPerfectoid p A' :=
    hξ'_dist.isIntegralPerfectoid_quotient
  have hA'_notUnit : Fact ¬IsUnit (p : A') :=
    hξ'_dist.fact_not_isUnit_natCast_quotient hξ'_rad
  have hA'_nt : Nontrivial A' := by
    have : Nontrivial (ModP A' p) := inferInstance
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (ModP A' p)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨⟨a, b, fun hab ↦ hxy (by rw [hab])⟩⟩
  have hA'_reg : IsSMulRegular A' (p : A') := by
    have hteich_nzd :
        Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) ∈ A'⁰ :=
      hξ'_dist.mk_teichmuller_mem_nonZeroDivisors hξ'_rad
        (nonZeroDivisorsLeft_eq_nonZeroDivisors (M₀ := S) ▸
          hS_reg.isLeftRegular.mem_nonZeroDivisorsLeft)
    obtain ⟨u', hu'⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ'_dist
    have hrel : Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) =
        -(Ideal.Quotient.mk (Ideal.span {ξ'}) (u' : WittVector p S)) * (p : A') := by
      have h0 : Ideal.Quotient.mk (Ideal.span {ξ'})
          (WittVector.teichmuller p tS + (p : WittVector p S) * (u' : WittVector p S)) = 0 := by
        rw [← hξ'_coeff0, ← hu']
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_add, map_mul, map_natCast, add_eq_zero_iff_eq_neg] at h0
      rw [h0, neg_mul, mul_comm]
    intro x y hxy
    have hp0 : (p : A') * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine mem_nonZeroDivisors_iff_left.mp hteich_nzd (x - y) ?_
    rw [hrel, mul_assoc, hp0, mul_zero]
  let mapAA' : A →+* A' :=
    (Ideal.Quotient.lift (Ideal.span {ξ})
      ((Ideal.Quotient.mk (Ideal.span {ξ'})).comp (WittVector.map ι_S))
      fun w hw ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hw
        rw [RingHom.comp_apply, map_mul, map_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
          ξ' ∈ Ideal.span {ξ'})).symm ▸ by rw [zero_mul]).comp eA.symm.toRingHom
  let _ : Algebra A A' := mapAA'.toAlgebra
  have hmapAA'_theta (w : WittVector p S₀) :
      algebraMap A A' (WittVector.fontaineTheta A p w) =
        Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w) := by
    change mapAA' (WittVector.fontaineTheta A p w) = _
    rw [← heA_mk w]
    simp only [mapAA', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply]
    rfl
  have hff1 : Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)})
      (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A')) := by
    have hmap_p : (Ideal.span {(p : A)}).map (algebraMap A A') = Ideal.span {(p : A')} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hmap_ξ : (Ideal.span {ξ}).map (WittVector.constantCoeff : WittVector p S₀ →+* S₀) =
        Ideal.span {ξ₀} := by
      rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply]
    have hmap_ξ' : (Ideal.span {ξ'}).map (WittVector.constantCoeff : WittVector p S →+* S) =
        (Ideal.span {ξ₀}).map ι_S := by
      rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply, hξ'_coeff0,
        Ideal.map_span, Set.image_singleton]
    let eModA : (A ⧸ Ideal.span {(p : A)}) ≃+* (S₀ ⧸ Ideal.span {ξ₀}) :=
      (Ideal.quotientEquiv _ _ eA.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
          ((Ideal.span {ξ}).wittVectorQuotientPEquiv.trans (Ideal.quotEquivOfEq hmap_ξ))
    let eModA' : (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A')) ≃+*
        (S ⧸ (Ideal.span {ξ₀}).map ι_S) :=
      (Ideal.quotEquivOfEq hmap_p).trans
        ((Ideal.span {ξ'}).wittVectorQuotientPEquiv.trans (Ideal.quotEquivOfEq hmap_ξ'))
    refine faithfullyFlat_of_ringEquiv eModA.symm eModA'.symm (fun r₀ ↦ ?_) hS_ff
    apply eModA'.injective
    rw [eModA'.apply_symm_apply]
    obtain ⟨r, rfl⟩ := eModA.surjective r₀
    rw [eModA.symm_apply_apply]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨w, rfl⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := A) a
    have hL : eModA' (algebraMap (A ⧸ Ideal.span {(p : A)}) _
        (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w))) =
        Ideal.Quotient.mk ((Ideal.span {ξ₀}).map ι_S) (ι_S (w.coeff 0)) := by
      have h1 : algebraMap (A ⧸ Ideal.span {(p : A)})
          (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A'))
          (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w)) =
          Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w)) := by
        rw [← hmapAA'_theta w]; rfl
      rw [h1]
      change Ideal.quotEquivOfEq hmap_ξ' ((Ideal.span {ξ'}).wittVectorQuotientPEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : A')})
          (Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w)))) = _
      rw [(Ideal.span {ξ'}).wittVectorQuotientPEquiv_mk_mk]
      change Ideal.Quotient.mk ((Ideal.span {ξ₀}).map ι_S) ((WittVector.map ι_S w).coeff 0) = _
      rw [WittVector.map_coeff]
    have hR : eModA (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w)) =
        Ideal.Quotient.mk (Ideal.span {ξ₀}) (w.coeff 0) := by
      have heA_symm : eA.symm (WittVector.fontaineTheta A p w) =
          Ideal.Quotient.mk (Ideal.span {ξ}) w := by
        rw [← heA_mk w, RingEquiv.symm_apply_apply]
      change Ideal.quotEquivOfEq hmap_ξ ((Ideal.span {ξ}).wittVectorQuotientPEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p S₀ ⧸ Ideal.span {ξ})})
          (eA.symm (WittVector.fontaineTheta A p w)))) = _
      rw [heA_symm, (Ideal.span {ξ}).wittVectorQuotientPEquiv_mk_mk]
      rfl
    rw [hL, hR]
    rfl
  have hff_all : ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A')) :=
    faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one hAp
      (by simpa only [map_natCast] using hA'_reg) hff1
  have : IsAdicComplete
      ((Ideal.span {ξ'}).map (WittVector.constantCoeff : WittVector p S →+* S)) S := by
    simpa only [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply,
      hξ'_coeff0] using hS_comp
  let τ : S ≃+* PreTilt A' p := (Ideal.span {ξ'}).equivPreTiltQuotient
  exact ⟨A', inferInstance, hA'_nt, inferInstance, hA'_perf, hA'_notUnit,
    Ideal.Quotient.mk (Ideal.span {ξ'}), τ, hA'_reg,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
    fun w ↦ (hmapAA'_theta w).symm,
    fun s ↦ (Ideal.span {ξ'}).equivPreTiltQuotient_untilt s,
    hff_all⟩

/-- **General Prismatic Perfectoid Extension Builder**: given a nontrivial `p`-torsion-free
integral perfectoid ring `A`, a generator `ξ` of `ker θ_A`, and any `PreTilt A p`-algebra `B` of
characteristic `p` in which `ξ.coeff 0` is regular and `B ⧸ (ξ.coeff 0) B` is faithfully flat
over `PreTilt A p ⧸ (ξ.coeff 0)`, the completed perfection `S := (ColimPerf p B)^^` yields a
nontrivial `p`-torsion-free integral perfectoid `A`-algebra `A' := W(S) ⧸ (ξ')` that is
`p`-completely faithfully flat over `A`. -/
theorem exists_perfectoid_of_prismBase {A : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ})
    {B : Type u} [CommRing B] [CharP B p] [Algebra (PreTilt A p) B]
    (hB_reg : IsSMulRegular B (algebraMap (PreTilt A p) B (ξ.coeff 0)))
    (hB_ff1 : Module.FaithfullyFlat (PreTilt A p ⧸ Ideal.span {ξ.coeff 0})
      (B ⧸ (Ideal.span {ξ.coeff 0}).map (algebraMap (PreTilt A p) B))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Nontrivial S) (_ : CharP S p) (_ : PerfectRing S p)
      (toS : B →+* S) (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A'))
      (mkS : WittVector p S →+* A') (τ : S ≃+* PreTilt A' p),
      IsSMulRegular A' (p : A') ∧
      mkS (WittVector.map (toS.comp (algebraMap (PreTilt A p) B)) ξ) = 0 ∧
      (∀ w : WittVector p (PreTilt A p),
        mkS (WittVector.map (toS.comp (algebraMap (PreTilt A p) B)) w) =
          algebraMap A A' (WittVector.fontaineTheta A p w)) ∧
      (∀ s : S, (τ s).untilt = mkS (WittVector.teichmuller p s)) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'))) := by
  let S₀ := PreTilt A p
  obtain ⟨_, _, eA, _⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  have hξ₀_reg : IsSMulRegular S₀ (ξ.coeff 0) :=
    isSMulRegular_coeff_zero_of_ker_fontaineTheta hAp hξ
  have hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ.coeff 0}) := by
    have : Nontrivial (ModP A p) := inferInstance
    have hmap : (Ideal.span {ξ}).map (WittVector.constantCoeff : WittVector p S₀ →+* S₀) =
        Ideal.span {ξ.coeff 0} := by
      rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply]
    let eMod : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* S₀ ⧸ Ideal.span {ξ.coeff 0} :=
      (Ideal.span {ξ}).wittVectorQuotientPEquiv.trans (Ideal.quotEquivOfEq hmap)
    let hModA : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* ModP A p :=
      Ideal.quotientEquiv _ _ eA (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact (hModA.symm.trans eMod).symm.toEquiv.nontrivial
  obtain ⟨S, _, hS_nt, hS_charP, hS_perf, toS, hS_reg, hS_comp, hS_ff⟩ :=
    exists_perfect_complete_of_prismBase hR₀_nt hξ₀_reg hB_reg hB_ff1
  let _ : Algebra S₀ S := (toS.comp (algebraMap S₀ B)).toAlgebra
  obtain ⟨A', _, hA'_nt, _, hA'_perf, hA'_notUnit, mkS, τ, hA'_reg, hmkS_ξ', hmkS_theta,
    hτ_untilt, hff_all⟩ :=
    exists_perfectoid_of_perfect_complete hAp hξ hS_reg hS_comp hS_ff
  exact ⟨S, inferInstance, hS_nt, hS_charP, hS_perf, toS, A', inferInstance, hA'_nt,
    inferInstance, hA'_perf, hA'_notUnit, mkS, τ, hA'_reg, hmkS_ξ', hmkS_theta, hτ_untilt,
    hff_all⟩

private lemma faithfullyFlat_quot_span_of_surj_ker {S₀ B P : Type u} [CommRing S₀] [CommRing B]
    [CommRing P] [Algebra S₀ B] {ξ₀ : S₀} [Algebra (S₀ ⧸ Ideal.span {ξ₀ ^ 1}) P]
    (π : B →+* P) (hsurj : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {algebraMap S₀ B ξ₀ ^ 1})
    (hcomm : ∀ s : S₀, π (algebraMap S₀ B s) =
      algebraMap (S₀ ⧸ Ideal.span {ξ₀ ^ 1}) P (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ 1}) s))
    (hff : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀ ^ 1}) P) :
    Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
      (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B)) := by
  have heq1 : Ideal.span {ξ₀ ^ 1} = Ideal.span {ξ₀} := by rw [pow_one]
  have hmap1 : (Ideal.span {ξ₀}).map (algebraMap S₀ B) = Ideal.span {algebraMap S₀ B ξ₀ ^ 1} := by
    rw [Ideal.map_span, Set.image_singleton, pow_one]
  let eR1 : (S₀ ⧸ Ideal.span {ξ₀ ^ 1}) ≃+* (S₀ ⧸ Ideal.span {ξ₀}) := Ideal.quotEquivOfEq heq1
  let eB1 : (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B)) ≃+* P :=
    (Ideal.quotEquivOfEq hmap1).trans
      ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))
  refine faithfullyFlat_of_ringEquiv eR1 eB1.symm (fun r ↦ ?_) hff
  apply eB1.injective
  rw [eB1.apply_symm_apply]
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h1 : eR1 (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ 1}) s) =
      Ideal.Quotient.mk (Ideal.span {ξ₀}) s := Ideal.quotEquivOfEq_mk heq1 s
  have h2 : algebraMap (S₀ ⧸ Ideal.span {ξ₀})
      (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B)) (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) =
      Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ B)) (algebraMap S₀ B s) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply S₀ (S₀ ⧸ Ideal.span {ξ₀}),
      IsScalarTower.algebraMap_apply S₀ B, Ideal.Quotient.algebraMap_eq]
  rw [h1, h2]
  have h3 : eB1 (Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ B)) (algebraMap S₀ B s)) =
      π (algebraMap S₀ B s) := by
    simp only [eB1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  rw [h3, hcomm s]

/-- **André's Lemma (`p`-completely faithfully flat integral perfectoid root extraction)**:
for every nontrivial `p`-torsion-free integral perfectoid ring `A` and every `g ∈ A`, there
exists a nontrivial `p`-torsion-free integral perfectoid `A`-algebra `A'` such that:
- `A' ⧸ (p ^ N) A'` is faithfully flat over `A ⧸ (p ^ N) A` for every `N : ℕ`;
- there is a tilt homomorphism `f_tilt : PreTilt A p →+* PreTilt A' p` intertwining `untilt`
  with `algebraMap A A'`;
- there exists `g_tilt : PreTilt A' p` with `g_tilt.untilt = algebraMap A A' g`. -/
theorem exists_perfectoid_roots_of_mem {A : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) (g : A) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A')),
      IsSMulRegular A' (p : A') ∧
      (∃ f_tilt : PreTilt A p →+* PreTilt A' p,
        ∀ x : PreTilt A p, (f_tilt x).untilt = algebraMap A A' x.untilt) ∧
      (∃ g_tilt : PreTilt A' p, g_tilt.untilt = algebraMap A A' g) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'))) := by
  let S₀ := PreTilt A p
  obtain ⟨ξ, hξ⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := A)
  obtain ⟨_, hξ_dist, eA, _⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  have hξ₀_reg : IsSMulRegular S₀ (ξ.coeff 0) :=
    isSMulRegular_coeff_zero_of_ker_fontaineTheta hAp hξ
  obtain ⟨gLift, hgLift⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (p := p) (A := A) g
  let ξ₀ : S₀ := ξ.coeff 0
  have hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ₀}) := by
    have : Nontrivial (ModP A p) := inferInstance
    have hmap : (Ideal.span {ξ}).map (WittVector.constantCoeff : WittVector p S₀ →+* S₀) =
        Ideal.span {ξ₀} := by
      rw [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply]
    let eMod : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* S₀ ⧸ Ideal.span {ξ₀} :=
      (Ideal.span {ξ}).wittVectorQuotientPEquiv.trans (Ideal.quotEquivOfEq hmap)
    let hModA : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* ModP A p :=
      Ideal.quotientEquiv _ _ eA (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact (hModA.symm.trans eMod).symm.toEquiv.nontrivial
  -- Stage 1: Inverse limit `B := prismLimitSubring ξ gLift`
  let B := prismLimitSubring (p := p) ξ gLift
  let ι_B : S₀ →+* B := baseToPrismLimit (p := p) ξ gLift
  let _ : Algebra S₀ B := ι_B.toAlgebra
  have hB_props := prismLimit_regular_and_quotient (p := p) hξ_dist hξ₀_reg gLift
  have hB_reg : IsSMulRegular B (algebraMap S₀ B ξ₀) := hB_props.1
  have hB_nt : Nontrivial B := by
    have hsurj1 := (hB_props.2 1).1
    have hbi1 := prismStageBasisMap_bijective (p := p) hξ_dist hξ₀_reg gLift 1
    have heq1 : Ideal.span {ξ₀ ^ 1} = Ideal.span {ξ₀} := by rw [pow_one]
    have hnt_r1 : Nontrivial (S₀ ⧸ Ideal.span {ξ₀ ^ 1}) :=
      (Ideal.quotEquivOfEq heq1).toEquiv.nontrivial
    let e0 : InfExp p := ⟨0, fun _ ↦ (Fact.out : p.Prime).pos⟩
    have hne : prismStageBasisMap (p := p) ξ gLift 1 (Finsupp.single e0 1) ≠
        prismStageBasisMap (p := p) ξ gLift 1 0 :=
      hbi1.1.ne (Finsupp.single_ne_zero.mpr one_ne_zero)
    obtain ⟨x, hx⟩ := hsurj1 (prismStageBasisMap (p := p) ξ gLift 1 (Finsupp.single e0 1))
    obtain ⟨y, hy⟩ := hsurj1 (prismStageBasisMap (p := p) ξ gLift 1 0)
    exact ⟨⟨x, y, fun hxy ↦ hne (by rw [← hx, ← hy, hxy])⟩⟩
  have hB_charP : CharP B p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast ι_B, CharP.cast_eq_zero S₀ p, map_zero])
  -- Check `B ⧸ (ι_B ξ₀)` is faithfully flat over `S₀ ⧸ (ξ₀)` via `PrismStage ξ gLift 1`
  have hB_ff1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
      (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B)) := by
    let φ1 := LinearEquiv.ofBijective (prismStageBasisMap (p := p) ξ gLift 1)
      (prismStageBasisMap_bijective (p := p) hξ_dist hξ₀_reg gLift 1)
    have : Nonempty (InfExp p) := ⟨⟨0, fun _ ↦ (Fact.out : p.Prime).pos⟩⟩
    have hff_stage : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀ ^ 1})
        (PrismStage (p := p) ξ gLift 1) :=
      faithfullyFlat_of_free_nonempty φ1
    refine faithfullyFlat_quot_span_of_surj_ker (prismLimitProj (p := p) ξ gLift 1)
      (hB_props.2 1).1 (hB_props.2 1).2 (fun s ↦ ?_) hff_stage
    change Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ 1}))
      (MvPolynomial.C s)) =
      Ideal.Quotient.mk _ (MvPolynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ 1}) s))
    rw [MvPolynomial.map_C]
  -- Stage 2: Build the completed perfection `S` and untilt `A'`
  obtain ⟨S, _, hS_nt, hS_charP, hS_perf, toS, A', _, hA'_nt, _, hA'_perf, hA'_notUnit, mkS, τ,
    hA'_reg, hmkS_ξ', hmkS_theta, hτ_untilt, hff_all⟩ :=
    exists_perfectoid_of_prismBase hAp hξ hB_reg hB_ff1
  let ι_S : S₀ →+* S := toS.comp (algebraMap S₀ B)
  let f_tilt : PreTilt A p →+* PreTilt A' p := τ.toRingHom.comp ι_S
  have hf_tilt : ∀ x : PreTilt A p, (f_tilt x).untilt = algebraMap A A' x.untilt := by
    intro x
    change (τ (ι_S x)).untilt = algebraMap A A' x.untilt
    rw [hτ_untilt (ι_S x), ← WittVector.map_teichmuller,
      hmkS_theta (WittVector.teichmuller p x), WittVector.fontaineTheta_teichmuller]
  -- Stage 3: Extract `g_tilt : PreTilt A' p` with `g_tilt.untilt = algebraMap A A' g`
  let _ : DeltaRing p (MvPolynomial ℕ (WittVector p S₀)) := mvPolyDeltaRing (p := p)
  let π : MvPolynomial ℕ (WittVector p S₀) →+* S :=
    (toS.comp (mvPolyToPrismLimit (p := p) ξ gLift)).comp
      (MvPolynomial.map (WittVector.constantCoeff (p := p) (R := S₀)))
  let ψ : MvPolynomial ℕ (WittVector p S₀) →δ[p] WittVector p S := WittVector.deltaLift p π
  let C_delta : WittVector p S₀ →δ[p] MvPolynomial ℕ (WittVector p S₀) :=
    ⟨MvPolynomial.C, fun w ↦ (mvPolyDelta_C (p := p) w).symm⟩
  have hψ_C : ψ.comp C_delta = WittVector.mapDeltaRingHom p ι_S := by
    refine (WittVector.eq_deltaLift (p := p) (g := ψ.comp C_delta)
        (f := ι_S.comp (WittVector.constantCoeff (p := p) (R := S₀))) fun w ↦ ?_).trans
      (WittVector.eq_deltaLift (p := p) (g := WittVector.mapDeltaRingHom p ι_S)
        (f := ι_S.comp (WittVector.constantCoeff (p := p) (R := S₀))) fun w ↦ ?_).symm
    · change (ψ (MvPolynomial.C w)).coeff 0 = ι_S (w.coeff 0)
      rw [WittVector.coeff_zero_deltaLift]
      simp only [π, RingHom.comp_apply, MvPolynomial.map_C, WittVector.constantCoeff_apply]
      rfl
    · exact WittVector.map_coeff ι_S w 0
  have hψ_E0 : ψ (prismEq (p := p) ξ gLift 0) = 0 := by
    refine wittVector_eq_zero_of_iterate_delta_coeff_zero (p := p) fun k ↦ ?_
    have hcomm : (DeltaRing.delta p)^[k] (ψ (prismEq (p := p) ξ gLift 0)) =
        ψ ((DeltaRing.delta p)^[k] (prismEq (p := p) ξ gLift 0)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ψ.map_delta]
    rw [hcomm, ← prismEq_eq_iterate_delta (p := p) ξ gLift k, WittVector.coeff_zero_deltaLift]
    change toS (mvPolyToPrismLimit (p := p) ξ gLift (prismEqModP (p := p) ξ gLift k)) = 0
    rw [mvPolyToPrismLimit_prismEqModP, map_zero]
  let zW : WittVector p S := ψ (MvPolynomial.C gLift + MvPolynomial.C ξ * MvPolynomial.X 0)
  have hzW_delta : DeltaRing.delta p zW = 0 := by
    rw [← ψ.map_delta]; exact hψ_E0
  have hzW_teich : zW = WittVector.teichmuller p (zW.coeff 0) :=
    wittVector_eq_teichmuller_of_delta_eq_zero (p := p) hzW_delta
  have hzW_expand :
      zW = WittVector.map ι_S gLift + WittVector.map ι_S ξ * ψ (MvPolynomial.X 0) := by
    change ψ (C_delta gLift + C_delta ξ * MvPolynomial.X 0) = _
    rw [map_add, map_mul]
    have hg_eq : ψ (C_delta gLift) = WittVector.map ι_S gLift := DFunLike.congr_fun hψ_C gLift
    have hξ_eq : ψ (C_delta ξ) = WittVector.map ι_S ξ := DFunLike.congr_fun hψ_C ξ
    rw [hg_eq, hξ_eq]
  let g_tilt : PreTilt A' p := τ (zW.coeff 0)
  have hg_tilt : g_tilt.untilt = algebraMap A A' g := by
    rw [hτ_untilt (zW.coeff 0), ← hzW_teich, hzW_expand, map_add, map_mul, hmkS_ξ', zero_mul,
      add_zero, hmkS_theta gLift, hgLift]
  exact ⟨A', inferInstance, hA'_nt, inferInstance, hA'_perf, hA'_notUnit, hA'_reg,
    ⟨f_tilt, hf_tilt⟩, ⟨g_tilt, hg_tilt⟩, hff_all⟩

end AndreLemmaMain

end DirectSummand
