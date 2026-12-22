module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.Flat.LocalCriterion
public import TauCeti.RingTheory.RegularLocalRing.Flat

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.Flat.Noetherian

/-!
# Residue Field Perfection for Complete Regular Local Rings

Given a complete Noetherian regular local ring `(R, 𝔪)` of mixed characteristic `(0, p)`
(`CharZero R`, `Fact p.Prime`, `CharP (ResidueField R) p`), this module constructs a faithfully
flat complete regular local `R`-algebra `R'` in the same universe with `(maximalIdeal R).map _ =
maximalIdeal R'`, `CharZero R'`, `CharP (ResidueField R') p`, and a **perfect** residue field
`PerfectRing (ResidueField R') p`.

## Construction

1. **Flatness of directed limits (`DirectSummand.flat_ringDirectLimit`)**: a directed colimit of
   flat `R`-algebras is flat over `R` via the equational criterion for flatness.
2. **`p`-basis of the residue field**: by Zorn's lemma, `k = ResidueField R` admits a maximal
   `p`-independent subset `B ⊆ k`. Minimality of `minpoly` over `k^p[F]` (whose `X^{r-1}`
   coefficient forces `r = p`) shows `k = Algebra.adjoin (k^p) B`, and Euclidean-division
   induction on `n` shows that `{∏_{b ∈ F} b^{e b} : e : F → Fin (p^n)}` is `k^{p^n}`-linearly
   independent for every finite `F ⊆ B` and `n : ℕ`.
3. **Finite free local approximations `R_{F, n}`**: for each `(F, n) : Finset B × ℕ`, the
   quotient `R_{F, n} = MvPolynomial F R ⧸ ⟨X_b^{p^n} - a_b⟩` (where `a_b ∈ R` lifts `b`) is
   explicitly free of rank `p^{n |F|}` over `R`, local with maximal ideal `𝔪 R_{F, n}`, and forms
   a directed system under `X_b ↦ X_b^{p^{m - n}}`.
4. **Colimit and `𝔪`-adic completion**: `S = colim R_{F, n}` is flat and local over `R` with
   `maximalIdeal S = 𝔪 S` and perfect residue field `ResidueField S`. Completing `S` at
   `maximalIdeal S` yields `R' = AdicCompletion (maximalIdeal S) S`, which is Noetherian, complete
   regular local, faithfully flat over `R`, of mixed characteristic `(0, p)`, with
   `ResidueField R' ≃+* ResidueField S` perfect.

## Main declarations

* `DirectSummand.flat_ringDirectLimit`: flatness of a directed colimit of flat `R`-algebras.
* `DirectSummand.exists_faithfullyFlat_perfectResidueField`: existence of the faithfully flat
  complete regular local `R`-algebra `R'` with perfect residue field.
-/

public section

open IsLocalRing Polynomial MvPolynomial

universe u v w

namespace DirectSummand

/-! ### Section 1: Flatness of Directed Limits of Flat Algebras -/

section DirectLimitFlat

variable {R : Type u} [CommRing R]
variable {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
variable (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (fun i j h ↦ f i j h)]

/-- Canonical `R`-algebra structure on a directed limit of `R`-algebras. -/
@[instance_reducible]
noncomputable def ringDirectLimitAlgebra :
    Algebra R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) :=
  ((Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) (Classical.arbitrary ι)).comp
    (algebraMap R (G (Classical.arbitrary ι)))).toAlgebra

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_algebraMap (i : ι) (r : R) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r) =
      algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := by
  let _ := ringDirectLimitAlgebra G f
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
  calc Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r)
      = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i k hik) (algebraMap R (G i) r)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hik _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k (algebraMap R (G k) r) := by
        rw [(f i k hik).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i₀ k hi₀k) (algebraMap R (G i₀) r)) := by
        rw [(f i₀ k hi₀k).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i₀ (algebraMap R (G i₀) r) :=
        Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hi₀k _
    _ = algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := rfl

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_smul (i : ι) (r : R) (x : G i) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (r • x) =
      r • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i x := by
  let _ := ringDirectLimitAlgebra G f
  dsimp only
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ringDirectLimit_of_algebraMap G f i r]

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
/-- Any finite family of elements in a directed limit of rings lifts to a single stage. -/
lemma ringDirectLimit_exists_common_stage :
    ∀ {l : ℕ} (x : Fin l → Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)),
      ∃ (i : ι) (y : Fin l → G i),
        ∀ a : Fin l, Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) = x a
  | 0, _ => ⟨Classical.arbitrary ι, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, x => by
    obtain ⟨i₁, y₁, hy₁⟩ :=
      ringDirectLimit_exists_common_stage (fun a : Fin l ↦ x a.castSucc)
    obtain ⟨i₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (x (Fin.last l))
    obtain ⟨k, h₁k, h₂k⟩ := directed_of (· ≤ ·) i₁ i₂
    refine ⟨k, Fin.snoc (fun a ↦ f i₁ k h₁k (y₁ a)) (f i₂ k h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom)
        h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) h₁k
        (y₁ b)).trans (hy₁ b)

/-- A directed colimit of flat `R`-algebras is flat over `R`. -/
theorem flat_ringDirectLimit [∀ i, Module.Flat R (G i)] :
    let _ := ringDirectLimitAlgebra G f
    Module.Flat R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) := by
  let _ := ringDirectLimitAlgebra G f
  refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
  obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G f x
  have hzero : Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
      (∑ a : Fin l, r a • y a) = 0 := by
    rw [map_sum]
    simpa only [ringDirectLimit_of_smul G f i, hy] using hrx
  obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hj' : ∑ a : Fin l, r a • (f i j hij (y a)) = 0 := by
    have hj1 : f i j hij (∑ a : Fin l, r a • y a) = 0 := hj
    simpa only [map_sum, map_smul] using hj1
  obtain ⟨m, c, z, hz, hrc⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat R (G j)) hj'
  refine ⟨m, c, fun b ↦ Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b),
    fun a ↦ ?_, hrc⟩
  calc x a = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) := (hy a).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (f i j hij (y a)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hij _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (∑ b, c a b • z b) := by
        rw [show f i j hij (y a) = ∑ b, c a b • z b from hz a]
    _ = ∑ b, c a b • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ringDirectLimit_of_smul G f j (c a b) (z b)

end DirectLimitFlat

/-! ### Section 2: `p`-Bases of Fields of Prime Characteristic -/

section PBasis

variable {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- The Frobenius image `k^p` as a subfield of `k`. -/
noncomputable def frobSubfield : Subfield k :=
  (frobenius k p).fieldRange

@[simp]
lemma mem_frobSubfield_iff {x : k} : x ∈ frobSubfield (k := k) p ↔ ∃ y : k, y ^ p = x :=
  Iff.rfl

/-- A subset `B ⊆ k` is `p`-independent if for every finite `F ⊆ B`, the monomials
`∏_{b ∈ F} b^{e b}` (`e : F → Fin p`) are linearly independent over `k^p`. -/
def IsPIndep [DecidableEq k] (B : Set k) : Prop :=
  ∀ (F : Finset k), (F : Set k) ⊆ B →
    ∀ (c : (F → Fin p) → k),
      (∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b : k) ^ (e b : ℕ)) = 0 →
      ∀ e, c e = 0

/-- For `F ⊆ B`, the subalgebra `k^p[F]` is in fact closed under inverses, hence a subfield. -/
private noncomputable def adjoinSubfield (S : Set k) : Subfield k where
  toSubring := (Algebra.adjoin (frobSubfield (k := k) p) S).toSubring
  inv_mem' := by
    intro x hx
    change x ∈ Algebra.adjoin (frobSubfield (k := k) p) S at hx
    change x⁻¹ ∈ Algebra.adjoin (frobSubfield (k := k) p) S
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxp : x ^ p ∈ frobSubfield (k := k) p := ⟨x, rfl⟩
      have hxp_inv : (x ^ p)⁻¹ ∈ frobSubfield (k := k) p :=
        (frobSubfield (k := k) p).inv_mem hxp
      have hpow : x ^ (p - 1) ∈ Algebra.adjoin (frobSubfield (k := k) p) S :=
        pow_mem hx (p - 1)
      have heq : x⁻¹ = (x ^ p)⁻¹ * x ^ (p - 1) := by
        have hp1 : 1 ≤ p := hp.out.one_le
        have hmul : x ^ p = x * x ^ (p - 1) := by
          conv_lhs => rw [← Nat.add_sub_cancel' hp1, pow_add, pow_one]
        rw [hmul, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one]
      rw [heq]
      exact mul_mem
        (Subalgebra.algebraMap_mem (Algebra.adjoin (frobSubfield (k := k) p) S)
          ⟨(x ^ p)⁻¹, hxp_inv⟩) hpow

/-- If `c ∉ K` for a subfield `K ⊇ k^p`, then `minpoly K c` has degree `p`. -/
private lemma natDegree_minpoly_eq_p (K : Subfield k) (hK : frobSubfield (k := k) p ≤ K)
    {c : k} (hc : c ∉ K) : (minpoly K c).natDegree = p := by
  classical
  have hcp : c ^ p ∈ K := hK ⟨c, rfl⟩
  let q : Polynomial K := Polynomial.X ^ p - Polynomial.C ⟨c ^ p, hcp⟩
  have hq_monic : q.Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    have h1 : (Polynomial.C (⟨c ^ p, hcp⟩ : K)).degree ≤ 0 := Polynomial.degree_C_le
    have h2 : (0 : WithBot ℕ) < (p : WithBot ℕ) := WithBot.coe_lt_coe.mpr hp.out.pos
    exact lt_of_le_of_lt h1 h2
  have hq_eval : Polynomial.aeval c q = 0 := by
    simp only [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self (c ^ p)
  have hint : IsIntegral K c := ⟨q, hq_monic, hq_eval⟩
  have hdvd : minpoly K c ∣ q := minpoly.dvd K c hq_eval
  have hdvd_map : (minpoly K c).map (algebraMap K k) ∣ (Polynomial.X - Polynomial.C c) ^ p := by
    have hmap : q.map (algebraMap K k) = (Polynomial.X - Polynomial.C c) ^ p := by
      rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, ← Polynomial.C_pow]
      rfl
    rw [← hmap]
    exact Polynomial.map_dvd (algebraMap K k) hdvd
  have hirr : Prime (Polynomial.X - Polynomial.C c : Polynomial k) :=
    (Polynomial.irreducible_X_sub_C c).prime
  obtain ⟨r, hr_le, hr_assoc⟩ := (dvd_prime_pow hirr p).mp hdvd_map
  have hmon1 : ((minpoly K c).map (algebraMap K k)).Monic :=
    (minpoly.monic hint).map (algebraMap K k)
  have hmon2 : ((Polynomial.X - Polynomial.C c : Polynomial k) ^ r).Monic :=
    (Polynomial.monic_X_sub_C c).pow r
  have heq_poly : (minpoly K c).map (algebraMap K k) = (Polynomial.X - Polynomial.C c) ^ r :=
    Polynomial.eq_of_monic_of_associated hmon1 hmon2 hr_assoc
  have hr_deg : (minpoly K c).natDegree = r := by
    have h1 : ((minpoly K c).map (algebraMap K k)).natDegree = (minpoly K c).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Subtype.val_injective) _
    rw [← h1, heq_poly, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hr_pos : 0 < r := hr_deg ▸ minpoly.natDegree_pos hint
  by_contra hne
  have hr_lt : r < p := lt_of_le_of_ne hr_le (hr_deg ▸ hne)
  -- Compare the `X^(r-1)` coefficient of `(X - C c)^r = (minpoly K c).map _`.
  have hcoeff_mem : ((Polynomial.X - Polynomial.C c : Polynomial k) ^ r).coeff (r - 1) ∈ K := by
    rw [← heq_poly, Polynomial.coeff_map]
    exact ((minpoly K c).coeff (r - 1)).property
  have hcoeff_eq :
      ((Polynomial.X - Polynomial.C c : Polynomial k) ^ r).coeff (r - 1) = -(r : k) * c := by
    rw [sub_eq_add_neg, add_pow]
    change (Polynomial.lcoeff k (r - 1)) _ = _
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (r + 1),
        (Polynomial.lcoeff k (r - 1))
          (Polynomial.X ^ i * (-Polynomial.C c) ^ (r - i) * (r.choose i : Polynomial k)) =
          if r - 1 = i then -(r : k) * c else 0 := by
      intro i hi
      have hC : (-Polynomial.C c : Polynomial k) ^ (r - i) * (r.choose i : Polynomial k) =
          Polynomial.C ((-c) ^ (r - i) * (r.choose i : k)) := by
        rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
          ← Polynomial.C_mul]
      rw [Polynomial.lcoeff_apply, mul_assoc, hC, mul_comm, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h
        have hsub : r - (r - 1) = 1 := by omega
        rw [hsub, pow_one, ← Nat.choose_symm (by omega : r - 1 ≤ r), hsub, Nat.choose_one_right]
        ring
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    have hmem_range : r - 1 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    simp [hmem_range]
  rw [hcoeff_eq] at hcoeff_mem
  have hr_ne0 : (r : k) ≠ 0 := by
    intro h0
    have hdvd_p : p ∣ r := (CharP.cast_eq_zero_iff k p r).mp h0
    exact Nat.not_dvd_of_pos_of_lt hr_pos hr_lt hdvd_p
  have hrc_mem : (r : k) * c ∈ K := by
    simpa [neg_mul] using K.neg_mem hcoeff_mem
  have hr_inv_mem : (r : k)⁻¹ ∈ K := K.inv_mem (natCast_mem K r)
  have hc_mem : c ∈ K := by
    have : c = (r : k)⁻¹ * ((r : k) * c) := by
      rw [← mul_assoc, inv_mul_cancel₀ hr_ne0, one_mul]
    rw [this]
    exact K.mul_mem hr_inv_mem hrc_mem
  exact hc hc_mem

/-- Extending a `p`-independent set by an element outside `k^p[B]` preserves `p`-independence. -/
private lemma isPIndep_insert [DecidableEq k] {B : Set k} (hB : IsPIndep p B) {c : k}
    (hc : c ∉ adjoinSubfield (k := k) p B) : IsPIndep p (insert c B) := by
  intro G hG a ha
  by_cases hcG : c ∈ G
  · let F : Finset k := G.erase c
    have hcF : c ∉ F := Finset.notMem_erase c G
    have hFB : (F : Set k) ⊆ B := by
      intro x hx
      have hxG : x ∈ G := Finset.mem_of_mem_erase hx
      have hne : x ≠ c := Finset.ne_of_mem_erase hx
      rcases Set.mem_insert_iff.mp (hG hxG) with rfl | hxB
      · exact (hne rfl).elim
      · exact hxB
    have hGeq : insert c F = G := Finset.insert_erase hcG
    let K : Subfield k := adjoinSubfield (k := k) p (F : Set k)
    have hK_le : K ≤ adjoinSubfield (k := k) p B := by
      intro x hx
      exact Algebra.adjoin_mono hFB hx
    have hcK : c ∉ K := fun h ↦ hc (hK_le h)
    have hK_frob : frobSubfield (k := k) p ≤ K := fun x hx ↦
      Subalgebra.algebraMap_mem (Algebra.adjoin (frobSubfield (k := k) p) (F : Set k)) ⟨x, hx⟩
    -- Reindex `e : G → Fin p` as `(j : Fin p, e' : F → Fin p)` via `Equiv`.
    let equiv : (G → Fin p) ≃ Fin p × (F → Fin p) :=
      { toFun := fun e ↦ (e ⟨c, hcG⟩, fun b ↦ e ⟨b.val, Finset.mem_of_mem_erase b.property⟩)
        invFun := fun ⟨j, e'⟩ x ↦
          if hx : x.val = c then j else e' ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
        left_inv := fun e ↦ by
          funext x
          by_cases hx : x.val = c
          · simp only [hx, ↓reduceDIte]
            congr 1; exact Subtype.ext hx.symm
          · simp [hx]
        right_inv := fun ⟨j, e'⟩ ↦ by
          ext
          · simp
          · rename_i b
            have hne : b.val ≠ c := Finset.ne_of_mem_erase b.property
            simp [hne] }
    have hprod_split (e : G → Fin p) :
        ∏ x : G, (x : k) ^ (e x : ℕ) =
          (∏ b : F, (b : k) ^ ((equiv e).2 b : ℕ)) * c ^ ((equiv e).1 : ℕ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨c, hcG⟩ : G)), mul_comm]
      congr 1
      refine (Finset.prod_bij (fun (b : F) _ ↦ (⟨b.val, Finset.mem_of_mem_erase b.property⟩ : G))
        (fun b _ ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ Finset.ne_of_mem_erase b.property (congrArg (Subtype.val : G → k) h),
            Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G → k) h))
        (fun x hx ↦
          ⟨⟨x.val, Finset.mem_erase.mpr
            ⟨fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h), x.property⟩⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    -- Define `d : Fin p → K` as the coefficient of `c^j`.
    have hd_mem (j : Fin p) :
        (∑ e' : F → Fin p,
          (a (equiv.symm (j, e'))) ^ p * ∏ b : F, (b : k) ^ (e' b : ℕ)) ∈ K := by
      refine sum_mem fun e' _ ↦ mul_mem (hK_frob ⟨_, rfl⟩) ?_
      refine prod_mem fun b _ ↦ pow_mem ?_ _
      exact Algebra.subset_adjoin b.property
    let d : Fin p → K := fun j ↦ ⟨_, hd_mem j⟩
    let P : Polynomial K := ∑ j : Fin p, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)
    have hP_eval : Polynomial.aeval c P = 0 := by
      have hsum : Polynomial.aeval c P =
          ∑ j : Fin p, ∑ e' : F → Fin p,
            (a (equiv.symm (j, e'))) ^ p *
              ((∏ b : F, (b : k) ^ (e' b : ℕ)) * c ^ (j : ℕ)) := by
        simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (d j : k) * c ^ (j : ℕ) = _
        simp only [d, Finset.sum_mul, mul_assoc]
      rw [hsum, ← Fintype.sum_prod_type']
      have hreidx : ∑ x : Fin p × (F → Fin p),
          (a (equiv.symm x)) ^ p * ((∏ b : F, (b : k) ^ (x.2 b : ℕ)) * c ^ (x.1 : ℕ)) =
          ∑ e : G → Fin p, (a e) ^ p * ∏ x : G, (x : k) ^ (e x : ℕ) := by
        refine Fintype.sum_equiv equiv.symm _ _ fun x ↦ ?_
        rw [hprod_split (equiv.symm x), Equiv.apply_symm_apply]
      rw [hreidx, ha]
    have hP_zero : P = 0 := by
      by_contra hP0
      have hdvd : minpoly K c ∣ P := minpoly.dvd K c hP_eval
      have hdeg_le : (minpoly K c).natDegree ≤ P.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hP0
      have hP_le : P.natDegree ≤ p - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
        refine (Polynomial.natDegree_C_mul_X_pow_le (d j) (j : ℕ)).trans ?_
        have := j.isLt
        omega
      rw [natDegree_minpoly_eq_p p K hK_frob hcK] at hdeg_le
      have := hp.out.pos
      omega
    intro e
    have hdj : (d (equiv e).1 : k) = 0 := by
      have hcoeff := congrArg (Polynomial.lcoeff K ((equiv e).1 : ℕ)) hP_zero
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hcoeff
      have hval : (∑ j : Fin p, if ((equiv e).1 : ℕ) = (j : ℕ) then d j else 0) =
          d (equiv e).1 := by
        rw [Finset.sum_eq_single (equiv e).1]
        · simp
        · intro j _ hj
          have : ((equiv e).1 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hval] at hcoeff
      exact congrArg Subtype.val hcoeff
    have hzero := hB F hFB (fun e' ↦ a (equiv.symm ((equiv e).1, e'))) hdj (equiv e).2
    simpa [Equiv.symm_apply_apply] using hzero
  · refine hB G (fun x hx ↦ ?_) a ha
    rcases Set.mem_insert_iff.mp (hG hx) with rfl | hxB
    · exact (hcG hx).elim
    · exact hxB

/-- Every field of prime characteristic `p` admits a `p`-basis `B ⊆ k`: a `p`-independent set
generating `k` over `k^p`. -/
theorem exists_pBasis [DecidableEq k] :
    ∃ B : Set k, IsPIndep p B ∧ Algebra.adjoin (frobSubfield (k := k) p) B = ⊤ := by
  let S : Set (Set k) := {B | IsPIndep p B}
  have hchain' : ∀ C ⊆ S, IsChain (· ⊆ ·) C → ∃ ub ∈ S, ∀ B ∈ C, B ⊆ ub := by
    intro C hCS hC
    by_cases hCe : C.Nonempty
    · refine ⟨⋃₀ C, ?_, fun B hB ↦ Set.subset_sUnion_of_mem hB⟩
      intro F hF
      have hex : ∃ B ∈ C, (F : Set k) ⊆ B := by
        induction F using Finset.cons_induction with
        | empty =>
          obtain ⟨B, hB⟩ := hCe
          exact ⟨B, hB, by simp⟩
        | cons x F' hx ih =>
          obtain ⟨B₁, hB₁C, hxB₁⟩ := Set.mem_sUnion.mp (hF (Finset.mem_cons_self x F'))
          obtain ⟨B₂, hB₂C, hF'B₂⟩ := ih fun y hy ↦ hF (Finset.mem_cons_of_mem hy)
          rcases hC.total hB₁C hB₂C with h12 | h21
          · exact ⟨B₂, hB₂C, fun y hy ↦ by
              rcases Finset.mem_cons.mp hy with rfl | hy'
              · exact h12 hxB₁
              · exact hF'B₂ hy'⟩
          · exact ⟨B₁, hB₁C, fun y hy ↦ by
              rcases Finset.mem_cons.mp hy with rfl | hy'
              · exact hxB₁
              · exact h21 (hF'B₂ hy')⟩
      intro a ha
      obtain ⟨B, hBC, hFB⟩ := hex
      exact (hCS hBC) F hFB a ha
    · refine ⟨∅, ?_, fun B hB ↦ (hCe ⟨B, hB⟩).elim⟩
      intro F hF a ha e
      have hFe : F = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hF)
      subst hFe
      let e0 : (∅ : Finset k) → Fin p := fun x ↦ (Finset.notMem_empty x.val x.property).elim
      have heq : ∀ f : (∅ : Finset k) → Fin p, f = e0 := fun f ↦
        funext fun x ↦ (Finset.notMem_empty x.val x.property).elim
      rw [Finset.sum_eq_single e0 (fun f _ hf ↦ (hf (heq f)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at ha
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at ha
      rw [heq e]
      exact eq_zero_of_pow_eq_zero ha
  obtain ⟨B, hBS, hBmax⟩ := zorn_subset S hchain'
  refine ⟨B, hBS, ?_⟩
  rw [eq_top_iff]
  intro c _
  change c ∈ adjoinSubfield (k := k) p B
  by_contra hc
  have hins : insert c B ∈ S := isPIndep_insert p hBS hc
  have hsub : insert c B ⊆ B := hBmax hins (Set.subset_insert c B)
  exact hc (Algebra.subset_adjoin (hsub (Set.mem_insert c B)))

/-- Induction on `n`: for any `p`-independent set `B` and finite `F ⊆ B`, the monomials
`∏_{b ∈ F} b^{e b}` (`e : F → Fin (p^n)`) are `k^{p^n}`-linearly independent. -/
theorem isPIndep_pow [DecidableEq k] {B : Set k} (hB : IsPIndep p B) (F : Finset k)
    (hFB : (F : Set k) ⊆ B) :
    ∀ (n : ℕ) (c : (F → Fin (p ^ n)) → k),
      (∑ e : F → Fin (p ^ n), (c e) ^ (p ^ n) * ∏ b : F, (b : k) ^ (e b : ℕ)) = 0 →
      ∀ e, c e = 0
  | 0, c, hc, e => by
    let e0 : F → Fin (p ^ 0) := fun _ ↦ ⟨0, Nat.one_pos⟩
    have heq : ∀ f : F → Fin (p ^ 0), f = e0 := fun f ↦
      funext fun x ↦ Fin.ext (Nat.lt_one_iff.mp (f x).isLt)
    rw [Finset.sum_eq_single e0 (fun f _ hf ↦ (hf (heq f)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hc
    have hprod : (∏ b : F, (b : k) ^ (e0 b : ℕ)) = 1 :=
      Finset.prod_eq_one fun b _ ↦ pow_zero _
    rw [hprod, mul_one, pow_zero, pow_one] at hc
    rwa [heq e]
  | n + 1, c, hc, e => by
    -- Split `Fin (p ^ (n + 1))` via Euclidean division by `p`: `e b = q b * p + r b`.
    let equiv : (F → Fin (p ^ (n + 1))) ≃ (F → Fin p) × (F → Fin (p ^ n)) :=
      { toFun := fun g ↦
          (fun b ↦ ⟨(g b : ℕ) % p, Nat.mod_lt _ hp.out.pos⟩,
           fun b ↦ ⟨(g b : ℕ) / p, Nat.div_lt_of_lt_mul
             (calc (g b : ℕ) < p ^ (n + 1) := (g b).isLt
                _ = p * p ^ n := pow_succ' p n)⟩)
        invFun := fun ⟨r, q⟩ b ↦
          ⟨(r b : ℕ) + p * (q b : ℕ), by
            have hr := (r b).isLt
            have hq := (q b).isLt
            have : (r b : ℕ) + p * (q b : ℕ) < p + p * (p ^ n - 1) := by
              have hq' : (q b : ℕ) ≤ p ^ n - 1 := Nat.le_sub_one_of_lt hq
              have := Nat.mul_le_mul_left p hq'
              omega
            have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
            calc (r b : ℕ) + p * (q b : ℕ) < p + p * (p ^ n - 1) := this
              _ = p * (1 + (p ^ n - 1)) := by ring
              _ = p * p ^ n := by rw [Nat.add_sub_cancel' hpn]
              _ = p ^ (n + 1) := by rw [pow_succ']⟩
        left_inv := fun g ↦ funext fun b ↦ Fin.ext (Nat.mod_add_div (g b : ℕ) p)
        right_inv := fun ⟨r, q⟩ ↦ by
          ext b
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (r b).isLt]
          · simp [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (r b).isLt] }
    let S_r (r : F → Fin p) : k :=
      ∑ q : F → Fin (p ^ n),
        (c (equiv.symm (r, q))) ^ (p ^ n) * ∏ b : F, (b : k) ^ (q b : ℕ)
    have hsum_r : ∑ r : F → Fin p, (S_r r) ^ p * ∏ b : F, (b : k) ^ (r b : ℕ) = 0 := by
      have h1 : ∀ r : F → Fin p,
          (S_r r) ^ p * ∏ b : F, (b : k) ^ (r b : ℕ) =
            ∑ q : F → Fin (p ^ n),
              (c (equiv.symm (r, q))) ^ (p ^ (n + 1)) *
                ∏ b : F, (b : k) ^ ((equiv.symm (r, q) b : ℕ)) := by
        intro r
        have hfrob : (S_r r) ^ p =
            ∑ q : F → Fin (p ^ n),
              ((c (equiv.symm (r, q))) ^ (p ^ n) * ∏ b : F, (b : k) ^ (q b : ℕ)) ^ p := by
          have h := map_sum (frobenius k p)
            (fun q : F → Fin (p ^ n) ↦
              (c (equiv.symm (r, q))) ^ (p ^ n) * ∏ b : F, (b : k) ^ (q b : ℕ)) Finset.univ
          simpa only [S_r, frobenius_def] using h
        rw [hfrob, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [mul_pow, ← pow_mul, ← pow_succ, mul_assoc, ← Finset.prod_pow,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← pow_mul, ← pow_add]
        congr 1
        simp only [equiv, Equiv.coe_fn_symm_mk, mul_comm, add_comm]
      simp_rw [h1]
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv equiv.symm _ _ fun _ ↦ rfl).trans hc
    have hSr0 : S_r (equiv e).1 = 0 := hB F hFB S_r hsum_r (equiv e).1
    have hzero :=
      isPIndep_pow hB F hFB n (fun q ↦ c (equiv.symm ((equiv e).1, q))) hSr0 (equiv e).2
    simpa [Equiv.symm_apply_apply] using hzero

end PBasis

/-! ### Section 3: Finite Free Local Approximations `R_{F, n}` -/

section StageRings

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField R) p]

/-- The defining ideal `⟨X_b^{p^n} - C (a b) : b ∈ F⟩` inside `MvPolynomial F R`. -/
noncomputable def stageIdeal {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) :
    Ideal (MvPolynomial F R) :=
  Ideal.span (Set.range fun b : F ↦
    MvPolynomial.X b ^ (p ^ n) - MvPolynomial.C (a b.val))

/-- The finite approximation algebra `R_{F, n} = MvPolynomial F R ⧸ stageIdeal`. -/
abbrev StageRing {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) : Type u :=
  MvPolynomial F R ⧸ stageIdeal (R := R) p a F n

/-- Basis monomial `∏_{b ∈ F} (mk (X b))^{e b}` in `StageRing p a F n`. -/
noncomputable def stageMonomial {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ)
    (e : F → Fin (p ^ n)) : StageRing (R := R) p a F n :=
  ∏ b : F, (Ideal.Quotient.mk (stageIdeal (R := R) p a F n) (MvPolynomial.X b)) ^ (e b : ℕ)

/-- Explicit `R`-linear projection `MvPolynomial F R →ₗ[R] ((F → Fin (p^n)) → R)` sending a
monomial `∏ X_b^{d b}` to `(∏ a_b^{d b / p^n}) • δ_{d mod p^n}`. -/
private noncomputable def stageEvalLinear
    {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) :
    MvPolynomial F R →ₗ[R] ((F → Fin (p ^ n)) → R) :=
  (MvPolynomial.basisMonomials F R).constr R fun d : F →₀ ℕ ↦
    (∏ b : F, a b.val ^ (d b / p ^ n)) •
      Pi.single (fun b : F ↦
        (⟨d b % p ^ n, Nat.mod_lt _ (pow_pos hp.out.pos n)⟩ : Fin (p ^ n))) (1 : R)

omit [CharP (ResidueField R) p] in
private lemma stageEvalLinear_monomial
    {B : Set (ResidueField R)} (a : B → R)
    (F : Finset B) (n : ℕ) (d : F →₀ ℕ) (r : R) :
    stageEvalLinear (R := R) p a F n (MvPolynomial.monomial d r) =
      (r * ∏ b : F, a b.val ^ (d b / p ^ n)) •
        Pi.single (fun b : F ↦
          (⟨d b % p ^ n, Nat.mod_lt _ (pow_pos hp.out.pos n)⟩ : Fin (p ^ n))) (1 : R) := by
  have hmon : MvPolynomial.monomial d r = r • MvPolynomial.basisMonomials F R d := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, stageEvalLinear, Module.Basis.constr_basis, smul_smul]

omit [CharP (ResidueField R) p] in
private lemma stageEvalLinear_eq_zero_of_mem_stageIdeal
    {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) {f : MvPolynomial F R}
    (hf : f ∈ stageIdeal (R := R) p a F n) :
    stageEvalLinear (R := R) p a F n f = 0 := by
  classical
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  let K : Ideal (MvPolynomial F R) :=
    { carrier := {f | ∀ g : MvPolynomial F R, stageEvalLinear (R := R) p a F n (g * f) = 0}
      zero_mem' := fun g ↦ by simp
      add_mem' := fun ha hb g ↦ by rw [mul_add, map_add, ha g, hb g, add_zero]
      smul_mem' := fun h f hf g ↦ by
        simpa [smul_eq_mul, mul_assoc] using hf (g * h) }
  have hsub : stageIdeal (R := R) p a F n ≤ K := by
    rw [stageIdeal, Ideal.span_le]
    rintro _ ⟨b₀, rfl⟩ g
    refine MvPolynomial.induction_on' (p := g) (fun d r ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_)
    · have hX : (MvPolynomial.X b₀ : MvPolynomial F R) ^ (p ^ n) =
          MvPolynomial.monomial (Finsupp.single b₀ (p ^ n)) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      have hC : (MvPolynomial.C (a b₀.val) : MvPolynomial F R) =
          MvPolynomial.monomial 0 (a b₀.val) := MvPolynomial.C_apply
      rw [mul_sub, hX, hC, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, add_zero, map_sub, stageEvalLinear_monomial, stageEvalLinear_monomial]
      have hmod : (fun b : F ↦
          (⟨(d + Finsupp.single b₀ (p ^ n)) b % p ^ n, Nat.mod_lt _ hpos⟩ : Fin (p ^ n))) =
          fun b : F ↦ ⟨d b % p ^ n, Nat.mod_lt _ hpos⟩ := by
        funext b
        by_cases hb : b = b₀
        · subst hb
          exact Fin.ext (by simp [Nat.add_mod_right])
        · exact Fin.ext (by simp [add_apply, Finsupp.single_eq_of_ne hb])
      have hprod : (∏ b : F, a b.val ^ ((d + Finsupp.single b₀ (p ^ n)) b / p ^ n)) =
          a b₀.val * ∏ b : F, a b.val ^ (d b / p ^ n) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀)]
        have hb₀ : (d + Finsupp.single b₀ (p ^ n)) b₀ / p ^ n = d b₀ / p ^ n + 1 := by
          simp [Nat.add_div_right _ hpos]
        rw [hb₀, pow_succ', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun b hb ↦ ?_
        have hne : b ≠ b₀ := Finset.ne_of_mem_erase hb
        simp [add_apply, Finsupp.single_eq_of_ne hne]
      rw [hmod, hprod, ← mul_assoc, mul_comm r (a b₀.val), sub_self]
    · rw [add_mul, map_add, h₁, h₂, add_zero]
  simpa using hsub hf 1

/-- Explicit `R`-basis `{∏_{b ∈ F} X_b^{e b} : e : F → Fin (p^n)}` of `StageRing p a F n`. -/
noncomputable def stageLinearEquiv
    {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) :
    StageRing (R := R) p a F n ≃ₗ[R] ((F → Fin (p ^ n)) → R) := by
  classical
  let I := stageIdeal (R := R) p a F n
  let toFun : StageRing (R := R) p a F n →ₗ[R] ((F → Fin (p ^ n)) → R) :=
    Submodule.liftQ (I.restrictScalars R) (stageEvalLinear (R := R) p a F n) fun f hf ↦
      LinearMap.mem_ker.mpr (stageEvalLinear_eq_zero_of_mem_stageIdeal p a F n hf)
  let invFun : ((F → Fin (p ^ n)) → R) →ₗ[R] StageRing (R := R) p a F n :=
    { toFun := fun c ↦ ∑ e : F → Fin (p ^ n), c e • stageMonomial (R := R) p a F n e
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hto_mon (e : F → Fin (p ^ n)) :
      toFun (stageMonomial (R := R) p a F n e) = Pi.single e 1 := by
    let d : F →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun b ↦ (e b : ℕ))
    have hmon_eq : stageMonomial (R := R) p a F n e =
        Ideal.Quotient.mk I (MvPolynomial.monomial d 1) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [map_pow]
      rfl
    rw [hmon_eq]
    change stageEvalLinear (R := R) p a F n (MvPolynomial.monomial d 1) = Pi.single e 1
    rw [stageEvalLinear_monomial, one_mul]
    have hprod : (∏ b : F, a b.val ^ (d b / p ^ n)) = 1 :=
      Finset.prod_eq_one fun b _ ↦ by
        have hlt : d b < p ^ n := (e b).isLt
        rw [Nat.div_eq_of_lt hlt, pow_zero]
    have hmod : (fun b : F ↦
        (⟨d b % p ^ n, Nat.mod_lt _ (pow_pos hp.out.pos n)⟩ : Fin (p ^ n))) = e := by
      funext b
      exact Fin.ext (Nat.mod_eq_of_lt (e b).isLt)
    rw [hprod, hmod, one_smul]
  have hright : ∀ c, toFun (invFun c) = c := fun c ↦ by
    simp only [invFun, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hto_mon]
    ext e
    simp [Pi.single_apply]
  have hspan : ∀ x : StageRing (R := R) p a F n,
      x ∈ Submodule.span R (Set.range (stageMonomial (R := R) p a F n)) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine MvPolynomial.induction_on' (p := f) (fun d r ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_)
    · suffices h : ∀ N : ℕ, ∀ d : F →₀ ℕ, (∑ b : F, d b) = N →
          Ideal.Quotient.mk I (MvPolynomial.monomial d 1) ∈
            Submodule.span R (Set.range (stageMonomial (R := R) p a F n)) by
        have hr : Ideal.Quotient.mk I (MvPolynomial.monomial d r) =
            r • Ideal.Quotient.mk I (MvPolynomial.monomial d 1) := by
          have h1 : MvPolynomial.monomial d r = r • MvPolynomial.monomial d 1 := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [h1]
          exact map_smul (Ideal.Quotient.mkₐ R I) r _
        rw [hr]
        exact Submodule.smul_mem _ r (h _ d rfl)
      intro N
      refine Nat.strong_induction_on N fun N ih d hd ↦ ?_
      by_cases hlt : ∀ b : F, d b < p ^ n
      · let e : F → Fin (p ^ n) := fun b ↦ ⟨d b, hlt b⟩
        have heq : Ideal.Quotient.mk I (MvPolynomial.monomial d 1) =
            stageMonomial (R := R) p a F n e := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
          refine Finset.prod_congr rfl fun b _ ↦ ?_
          rw [map_pow]
        rw [heq]
        exact Submodule.subset_span ⟨e, rfl⟩
      · push Not at hlt
        obtain ⟨b₀, hb₀⟩ := hlt
        let d' : F →₀ ℕ := d - Finsupp.single b₀ (p ^ n)
        have hd_eq : d = d' + Finsupp.single b₀ (p ^ n) := by
          ext b
          by_cases hb : b = b₀
          · subst hb
            simp only [d', add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [d', add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hb]
        have hlt_sum : ∑ b : F, d' b < N := by
          have hsum_eq : ∑ b : F, d b = (∑ b : F, d' b) + p ^ n := by
            conv_lhs => rw [hd_eq]
            simp only [add_apply, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single b₀]
            · simp
            · intro b _ hb; simp [Finsupp.single_eq_of_ne hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hpos : 0 < p ^ n := pow_pos hp.out.pos n
          omega
        have hrel : Ideal.Quotient.mk I (MvPolynomial.X b₀ ^ (p ^ n)) =
            Ideal.Quotient.mk I (MvPolynomial.C (a b₀.val)) := by
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span ⟨b₀, rfl⟩
        have hstep : Ideal.Quotient.mk I (MvPolynomial.monomial d 1) =
            a b₀.val • Ideal.Quotient.mk I (MvPolynomial.monomial d' 1) := by
          have hX : (MvPolynomial.X b₀ : MvPolynomial F R) ^ (p ^ n) =
              MvPolynomial.monomial (Finsupp.single b₀ (p ^ n)) 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          calc Ideal.Quotient.mk I (MvPolynomial.monomial d 1)
              = Ideal.Quotient.mk I
                  (MvPolynomial.monomial d' 1 * MvPolynomial.X b₀ ^ (p ^ n)) := by
                rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, ← hd_eq]
            _ = Ideal.Quotient.mk I (MvPolynomial.monomial d' 1) *
                  Ideal.Quotient.mk I (MvPolynomial.C (a b₀.val)) := by
                rw [map_mul, hrel]
            _ = a b₀.val • Ideal.Quotient.mk I (MvPolynomial.monomial d' 1) := by
                rw [mul_comm]
                exact ((Algebra.smul_def (a b₀.val)
                  (Ideal.Quotient.mk I (MvPolynomial.monomial d' 1))).symm)
        rw [hstep]
        exact Submodule.smul_mem _ (a b₀.val) (ih _ hlt_sum d' rfl)
    · rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
  have hleft : ∀ x, invFun (toFun x) = x := fun x ↦ by
    have hx := hspan x
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have : toFun (∑ e, c e • stageMonomial (R := R) p a F n e) = c := hright c
    rw [this]
    rfl
  exact LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)

omit [CharP (ResidueField R) p] in
lemma stageLinearEquiv_symm_apply {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ)
    [Fintype (F → Fin (p ^ n))] (c : (F → Fin (p ^ n)) → R) :
    (stageLinearEquiv (R := R) p a F n).symm c =
      ∑ e : F → Fin (p ^ n), c e • stageMonomial (R := R) p a F n e := by
  unfold stageLinearEquiv
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact congrArg (fun ft : Fintype (F → Fin (p ^ n)) ↦ @Finset.univ _ ft)
    (Subsingleton.elim _ _)

omit [CharP (ResidueField R) p] in
lemma stageRing_free {B : Set (ResidueField R)} (a : B → R)
    (F : Finset B) (n : ℕ) :
    Module.Free R (StageRing (R := R) p a F n) :=
  Module.Free.of_equiv (stageLinearEquiv (R := R) p a F n).symm

omit [CharP (ResidueField R) p] in
lemma stageRing_finite {B : Set (ResidueField R)} (a : B → R)
    (F : Finset B) (n : ℕ) :
    Module.Finite R (StageRing (R := R) p a F n) :=
  Module.Finite.equiv (stageLinearEquiv (R := R) p a F n).symm

/-- When `B` is `p`-independent and `a` lifts `B`, `StageRing p a F n` is a local ring whose
maximal ideal is the extension of `maximalIdeal R`. -/
theorem stageRing_isLocalRing_and_maximalIdeal [DecidableEq (ResidueField R)]
    {B : Set (ResidueField R)} (hB : IsPIndep (k := ResidueField R) p B)
    (a : B → R) (ha : ∀ b : B, IsLocalRing.residue R (a b) = b.val) (F : Finset B) (n : ℕ) :
    IsLocalRing (StageRing (R := R) p a F n) ∧
      ((maximalIdeal R).map (algebraMap R (StageRing (R := R) p a F n))).IsMaximal := by
  let I := stageIdeal (R := R) p a F n
  let A := StageRing (R := R) p a F n
  let k := ResidueField R
  let f : R →+* k := (iterateFrobenius k p n).comp (IsLocalRing.residue R)
  let ψ : MvPolynomial F R →+* k := MvPolynomial.eval₂Hom f (fun b : F ↦ b.val.val)
  have hker_le : I ≤ RingHom.ker ψ := by
    dsimp only [I]
    rw [stageIdeal, Ideal.span_le]
    rintro _ ⟨b₀, rfl⟩
    change MvPolynomial.X b₀ ^ p ^ n - MvPolynomial.C (a b₀.val) ∈ RingHom.ker ψ
    rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    simp only [f, RingHom.comp_apply, ha b₀.val, iterateFrobenius_def, sub_self]
  let φ : A →+* k := Ideal.Quotient.lift I ψ fun g hg ↦ RingHom.mem_ker.mp (hker_le hg)
  have hφ_mon (e : F → Fin (p ^ n)) :
      φ (stageMonomial (R := R) p a F n e) = ∏ b : F, (b.val.val : k) ^ (e b : ℕ) := by
    simp only [stageMonomial, map_prod, map_pow]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    change (ψ (MvPolynomial.X b)) ^ (e b : ℕ) = _
    simp [ψ]
  have hφ_alg (r : R) : φ (algebraMap R A r) = (IsLocalRing.residue R r) ^ (p ^ n) := by
    change ψ (MvPolynomial.C r) = _
    simp [ψ, f, iterateFrobenius_def]
  have hsmul (r : R) (x : A) : r • x = algebraMap R A r * x := Algebra.smul_def r x
  let mA : Ideal A := (maximalIdeal R).map (algebraMap R A)
  have hker_eq : RingHom.ker φ = mA := by
    refine le_antisymm ?_ ?_
    · intro x hx
      let e_eq := stageLinearEquiv (R := R) p a F n
      let c := e_eq x
      have hx_eq : x = ∑ e : F → Fin (p ^ n), c e • stageMonomial (R := R) p a F n e := by
        rw [← stageLinearEquiv_symm_apply (R := R) p a F n c]
        exact (e_eq.symm_apply_apply x).symm
      have h0 : ∑ e : F → Fin (p ^ n),
          (IsLocalRing.residue R (c e)) ^ (p ^ n) * ∏ b : F, (b.val.val : k) ^ (e b : ℕ) = 0 := by
        have h1 : φ x = 0 := RingHom.mem_ker.mp hx
        rw [hx_eq, map_sum] at h1
        simpa only [hsmul, map_mul, hφ_alg, hφ_mon] using h1
      let F' : Finset k := F.map ⟨Subtype.val, Subtype.val_injective⟩
      have hF'B : (F' : Set k) ⊆ B := by
        intro y hy
        simp only [F', Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_coe] at hy
        obtain ⟨b, _, rfl⟩ := hy
        exact b.property
      let eqF : F ≃ F' :=
        { toFun := fun b ↦ ⟨b.val.val, Finset.mem_map.mpr ⟨b.val, b.property, rfl⟩⟩
          invFun := fun y ↦
            ⟨⟨y.val, hF'B y.property⟩, by
              obtain ⟨b, hbF, hby⟩ := Finset.mem_map.mp y.property
              have hbeq : b = ⟨y.val, hF'B y.property⟩ := Subtype.ext (by simpa using hby)
              exact hbeq ▸ hbF⟩
          left_inv := fun b ↦ by ext; rfl
          right_inv := fun y ↦ by ext; rfl }
      let eqExp : (F → Fin (p ^ n)) ≃ (F' → Fin (p ^ n)) :=
        Equiv.arrowCongr eqF (Equiv.refl _)
      have h0' : ∑ e' : F' → Fin (p ^ n),
          (IsLocalRing.residue R (c (eqExp.symm e'))) ^ (p ^ n) *
            ∏ y : F', (y : k) ^ (e' y : ℕ) = 0 := by
        refine (Fintype.sum_equiv eqExp.symm _ _ fun e' ↦ ?_).trans h0
        congr 1
        refine (Fintype.prod_equiv eqF _ _ fun b ↦ ?_).symm
        simp [eqExp, eqF]
      have hc_mem (e : F → Fin (p ^ n)) : c e ∈ maximalIdeal R := by
        have hres0 : IsLocalRing.residue R (c (eqExp.symm (eqExp e))) = 0 :=
          isPIndep_pow (k := k) p hB F' hF'B n
            (fun e' ↦ IsLocalRing.residue R (c (eqExp.symm e'))) h0' (eqExp e)
        rw [Equiv.symm_apply_apply] at hres0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hres0
      rw [hx_eq]
      refine Ideal.sum_mem _ fun e _ ↦ ?_
      rw [hsmul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc_mem e))
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, hφ_alg]
      have h0 : IsLocalRing.residue R r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [h0, zero_pow (pow_ne_zero n hp.out.ne_zero)]
  have hinj_quot : Function.Injective (Ideal.Quotient.lift mA φ fun x hx ↦
      RingHom.mem_ker.mp (hker_eq.symm ▸ hx)) := by
    intro x₁ x₂ h
    obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [Ideal.Quotient.eq]
    have : φ (y₁ - y₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    exact hker_eq ▸ (RingHom.mem_ker.mpr this)
  have hdom : IsDomain (A ⧸ mA) :=
    Function.Injective.isDomain (Ideal.Quotient.lift mA φ _) hinj_quot
  have hmA_prime : mA.IsPrime := (Ideal.Quotient.isDomain_iff_prime mA).mp hdom
  have hint_R : (algebraMap R A).IsIntegral :=
    have := stageRing_finite (R := R) p a F n
    fun x ↦ (Algebra.IsIntegral.of_finite R A).isIntegral x
  have hmA_comap : mA.comap (algebraMap R A) = maximalIdeal R := by
    refine (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le ?_ (Ideal.le_comap_map) |>.symm
    intro htop
    have h1 : (1 : A) ∈ mA := by
      have : (1 : R) ∈ mA.comap (algebraMap R A) := htop ▸ Submodule.mem_top
      simpa using this
    exact hmA_prime.ne_top (Ideal.eq_top_of_isUnit_mem mA h1 isUnit_one)
  have hmA_max : mA.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R A) hint_R mA
      (hmA_comap.symm ▸ IsLocalRing.maximalIdeal.isMaximal R)
  refine ⟨IsLocalRing.of_unique_max_ideal ⟨mA, hmA_max, fun Q hQ ↦ ?_⟩, hmA_max⟩
  have hcomap : (Q.comap (algebraMap R A)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R A) hint_R Q
  have hcomap_eq : Q.comap (algebraMap R A) = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal hcomap
  have hle : mA ≤ Q := by
    rw [Ideal.map_le_iff_le_comap, hcomap_eq]
  exact (hmA_max.eq_of_le hQ.ne_top hle).symm

/-! ### Section 4: Directed System `R_{F, n}`, Colimit, and Completion -/

/-- Index type `Finset B × ℕ` for the perfection tower. -/
abbrev PerfIdx (B : Set (ResidueField R)) : Type u := Finset B × ℕ

/-- Transition `R`-algebra map `R_{F, n} →ₐ[R] R_{G, m}` sending `X_b ↦ X_b^{p^{m - n}}`. -/
noncomputable def stageTrans {B : Set (ResidueField R)} (a : B → R)
    {i j : PerfIdx (R := R) B} (h : i ≤ j) :
    StageRing (R := R) p a i.1 i.2 →ₐ[R] StageRing (R := R) p a j.1 j.2 := by
  let g : MvPolynomial i.1 R →ₐ[R] StageRing (R := R) p a j.1 j.2 :=
    MvPolynomial.aeval fun b : i.1 ↦
      (Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b.val, h.1 b.property⟩)) ^ (p ^ (j.2 - i.2))
  refine Ideal.Quotient.liftₐ (stageIdeal (R := R) p a i.1 i.2) g ?_
  intro f hf
  have hsub : stageIdeal (R := R) p a i.1 i.2 ≤ RingHom.ker g.toRingHom := by
    rw [stageIdeal, Ideal.span_le]
    rintro _ ⟨b₀, rfl⟩
    change g (MvPolynomial.X b₀ ^ (p ^ i.2) - MvPolynomial.C (a b₀.val)) = 0
    rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel h.2]
    change Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b₀.val, h.1 b₀.property⟩) ^ (p ^ j.2) -
      Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2) (MvPolynomial.C (a b₀.val)) = 0
    rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨⟨b₀.val, h.1 b₀.property⟩, rfl⟩
  exact RingHom.mem_ker.mp (hsub hf)

omit hp [CharP (ResidueField R) p] in
private lemma stageTrans_mk_X {B : Set (ResidueField R)} (a : B → R)
    {i j : PerfIdx (R := R) B} (h : i ≤ j) (b : i.1) :
    stageTrans (R := R) p a h
        (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.X b)) =
      (Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b.val, h.1 b.property⟩)) ^ (p ^ (j.2 - i.2)) := by
  change (MvPolynomial.aeval fun b : i.1 ↦
      (Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b.val, h.1 b.property⟩)) ^ (p ^ (j.2 - i.2))) (MvPolynomial.X b) = _
  rw [MvPolynomial.aeval_X]

omit hp [CharP (ResidueField R) p] in
private lemma stageTrans_directedSystem {B : Set (ResidueField R)} (a : B → R) :
    DirectedSystem (fun i : PerfIdx (R := R) B ↦ StageRing (R := R) p a i.1 i.2)
      (fun _ _ h ↦ (stageTrans (R := R) p a h)) where
  map_self i x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (stageTrans (R := R) p a le_rfl).comp (Ideal.Quotient.mkₐ R _) f =
      Ideal.Quotient.mkₐ R _ f
    congr 1
    apply MvPolynomial.algHom_ext
    intro b
    simp [stageTrans_mk_X]
  map_map a₁ b₁ c₁ h₁ h₂ x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ((stageTrans (R := R) p a h₂).comp (stageTrans (R := R) p a h₁)).comp
        (Ideal.Quotient.mkₐ R _) f =
      (stageTrans (R := R) p a (h₁.trans h₂)).comp (Ideal.Quotient.mkₐ R _) f
    congr 1
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, stageTrans_mk_X, map_pow, ← pow_mul,
      ← pow_add]
    have hsub : a₁.2 - b₁.2 + (b₁.2 - c₁.2) = a₁.2 - c₁.2 := by
      have hbc : c₁.2 ≤ b₁.2 := h₁.2
      have hba : b₁.2 ≤ a₁.2 := h₂.2
      omega
    rw [hsub]

end StageRings

section LocalPerfection

/-- **Residue Field Perfection Theorem (Local Noetherian Form)**: every Noetherian local ring `R`
with residue characteristic `p` admits a faithfully flat complete Noetherian local `R`-algebra `R'`
in the same universe with `(maximalIdeal R).map _ = maximalIdeal R'`, `CharP (ResidueField R') p`,
and `PerfectRing (ResidueField R') p`. -/
theorem exists_faithfullyFlat_perfectResidueField_of_local
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsLocalRing R') (_ : IsNoetherianRing R')
      (_ : IsAdicComplete (maximalIdeal R') R')
      (_ : Algebra R R') (_ : Module.FaithfullyFlat R R')
      (_ : CharP (ResidueField R') p),
      PerfectRing (ResidueField R') p ∧
        (maximalIdeal R).map (algebraMap R R') = maximalIdeal R' := by
  classical
  -- Step 1: Pick a `p`-basis `B` of `k = ResidueField R` and lift each `b ∈ B` to `a b ∈ R`.
  obtain ⟨B, hB_indep, hB_gen⟩ := exists_pBasis (k := ResidueField R) p
  have hlift : ∀ b : B, ∃ r : R, IsLocalRing.residue R r = b.val :=
    fun b ↦ Ideal.Quotient.mk_surjective b.val
  choose a ha using hlift
  -- Step 2: Form the directed colimit `S := colim_{F, n} R_{F, n}`.
  let G : PerfIdx (R := R) B → Type u := fun i ↦ StageRing (R := R) p a i.1 i.2
  let f : ∀ i j, i ≤ j → G i →ₐ[R] G j := fun _ _ h ↦ stageTrans (R := R) p a h
  have : Nonempty (PerfIdx (R := R) B) := ⟨(∅, 0)⟩
  have : IsDirectedOrder (PerfIdx (R := R) B) :=
    ⟨fun i j ↦ ⟨(i.1 ∪ j.1, max i.2 j.2),
      ⟨Finset.subset_union_left, le_max_left _ _⟩,
      ⟨Finset.subset_union_right, le_max_right _ _⟩⟩⟩
  have hdir : DirectedSystem G (fun i j h ↦ f i j h) := stageTrans_directedSystem (R := R) p a
  have hdir_ring : DirectedSystem G (fun i j h ↦ (f i j h).toRingHom) := hdir
  let S : Type u := Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)
  let _ : Algebra R S := ringDirectLimitAlgebra G f
  have hflat_stages : ∀ i, Module.Flat R (G i) := fun i ↦
    have := stageRing_free (R := R) p a i.1 i.2
    inferInstance
  have hflat_S : Module.Flat R S := flat_ringDirectLimit G f
  -- Step 3: Prove `S` is local with `maximalIdeal S = (maximalIdeal R).map (algebraMap R S)`.
  let J : Ideal S := (maximalIdeal R).map (algebraMap R S)
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ J := htop ▸ Submodule.mem_top
    -- Express `1 ∈ J` via `Submodule.mem_span_set'`.
    have h1' : (1 : S) ∈ Ideal.span ((algebraMap R S) '' (maximalIdeal R : Set R)) := h1
    rw [Submodule.mem_span_set'] at h1'
    obtain ⟨n, s, g, hg⟩ := h1'
    choose r hr_mem hr_eq using fun t : Fin n ↦ (g t).property
    obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G f s
    have hof : Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
        (1 - ∑ t : Fin n, y t * algebraMap R (G i) (r t)) = 0 := by
      rw [map_sub, map_one, map_sum]
      have hsum : (∑ t : Fin n,
          Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
            (y t * algebraMap R (G i) (r t))) = 1 := by
        calc _ = ∑ t : Fin n, s t * algebraMap R S (r t) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [map_mul, hy t, ringDirectLimit_of_algebraMap G f i]
          _ = ∑ t : Fin n, s t * (g t : S) := by
              refine Finset.sum_congr rfl fun t _ ↦ by rw [hr_eq t]
          _ = 1 := hg
      rw [hsum, sub_self]
    obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hof
    have h1_mem : (1 : G j) ∈ (maximalIdeal R).map (algebraMap R (G j)) := by
      have h1_eq : (1 : G j) = ∑ t : Fin n, f i j hij (y t) * algebraMap R (G j) (r t) := by
        rw [map_sub, map_one, map_sum, sub_eq_zero] at hj
        refine hj.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
        rw [map_mul]
        change f i j hij (y t) * f i j hij (algebraMap R (G i) (r t)) = _
        rw [(f i j hij).commutes]
      rw [h1_eq]
      exact Ideal.sum_mem _ fun t _ ↦
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hr_mem t))
    have hmax_j := (stageRing_isLocalRing_and_maximalIdeal p hB_indep a ha j.1 j.2).2
    exact hmax_j.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have hunit_of_notMem : ∀ x : S, x ∉ J → IsUnit x := by
    intro x hx
    obtain ⟨i, y, rfl⟩ := Ring.DirectLimit.exists_of x
    have hloc := (stageRing_isLocalRing_and_maximalIdeal p hB_indep a ha i.1 i.2).1
    have hmax := (stageRing_isLocalRing_and_maximalIdeal p hB_indep a ha i.1 i.2).2
    have hm_eq : maximalIdeal (G i) = (maximalIdeal R).map (algebraMap R (G i)) :=
      (IsLocalRing.eq_maximalIdeal hmax).symm
    have hy : y ∉ maximalIdeal (G i) := by
      intro hym
      rw [hm_eq] at hym
      apply hx
      have hle : ((maximalIdeal R).map (algebraMap R (G i))).map
          (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i) ≤ J := by
        rw [Ideal.map_map]
        have hcomp : (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i).comp
            (algebraMap R (G i)) = algebraMap R S :=
          RingHom.ext fun r ↦ ringDirectLimit_of_algebraMap G f i r
        rw [hcomp]
      exact hle (Ideal.mem_map_of_mem _ hym)
    exact ((IsLocalRing.notMem_maximalIdeal.mp hy)).map
      (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i)
  have hS_nontriv : Nontrivial S := nontrivial_iff.mpr ⟨0, 1, fun h ↦
    hJ_ne_top (Ideal.eq_top_of_isUnit_mem J (h ▸ J.zero_mem) isUnit_one)⟩
  have hJ_max : J.IsMaximal :=
    ⟨hJ_ne_top, fun K hJK ↦ by
      obtain ⟨x, hxK, hxJ⟩ := exists_mem_notMem_of_lt hJK
      exact Ideal.eq_top_of_isUnit_mem K hxK (hunit_of_notMem x hxJ)⟩
  have hS_local : IsLocalRing S :=
    IsLocalRing.of_unique_max_ideal ⟨J, hJ_max, fun Q hQ ↦ by
      have hle : Q ≤ J := fun x hxQ ↦ by
        by_contra hxJ
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hxQ (hunit_of_notMem x hxJ))
      exact hQ.eq_of_le hJ_ne_top hle⟩
  have hmax_S : maximalIdeal S = J := (IsLocalRing.eq_maximalIdeal hJ_max).symm
  -- Step 4: Prove `ResidueField S` has `CharP _ p` and is `PerfectRing _ p`.
  have hS_isLocalHom : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_tfae (algebraMap R S)).out 1 3).mpr hmax_S.symm.le
  let resMap : ResidueField R →+* ResidueField S :=
    IsLocalRing.ResidueField.map (algebraMap R S)
  have hCharP_S : CharP (ResidueField S) p :=
    RingHom.charP_iff_charP resMap p |>.mp inferInstance
  have hPerf_S : PerfectRing (ResidueField S) p := by
    refine PerfectRing.ofSurjective (ResidueField S) p fun z ↦ ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨i, y, rfl⟩ := Ring.DirectLimit.exists_of s
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective y
    let mkS : StageRing (R := R) p a i.1 i.2 →+* ResidueField S :=
      (IsLocalRing.residue S).comp (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i)
    -- Every element in the range of `frobenius (ResidueField S) p` forms a subring!
    let P : Subring (ResidueField S) := (frobenius (ResidueField S) p).range
    suffices h : mkS (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) poly) ∈ P by
      obtain ⟨w, hw⟩ := h
      exact ⟨w, hw⟩
    refine MvPolynomial.induction_on
      (motive := fun poly ↦ mkS (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) poly) ∈ P)
      poly (fun r ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_) (fun p₁ b h₁ ↦ ?_)
    · -- Coefficient `r ∈ R`: `mkS (C r) = resMap (residue R r)`.
      have hC_eq : mkS (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.C r)) =
          resMap (IsLocalRing.residue R r) := by
        change IsLocalRing.residue S
            (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r)) =
          IsLocalRing.ResidueField.map (algebraMap R S) (IsLocalRing.residue R r)
        rw [ringDirectLimit_of_algebraMap G f i r, IsLocalRing.ResidueField.map_residue]
      rw [hC_eq]
      -- Since `k = Algebra.adjoin (k^p) B`, `resMap` maps all of `k` into `P`!
      have hmem_adj : IsLocalRing.residue R r ∈
          Algebra.adjoin (frobSubfield (k := ResidueField R) p) B := by
        rw [hB_gen]; trivial
      refine Algebra.adjoin_induction (hx := hmem_adj) (mem := fun b hb ↦ ?_)
        (algebraMap := fun c ↦ ?_)
        (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact P.add_mem hx hy)
        (mul := fun x y _ _ hx hy ↦ by rw [map_mul]; exact P.mul_mem hx hy)
      · -- Generator `b ∈ B`: in `R_{({⟨b, hb⟩}, 1)}`, `X^p = a ⟨b, hb⟩`!
        let bB : B := ⟨b, hb⟩
        let idx1 : PerfIdx (R := R) B := ({bB}, 1)
        let x1 : G idx1 := Ideal.Quotient.mk (stageIdeal (R := R) p a {bB} 1)
          (MvPolynomial.X ⟨bB, Finset.mem_singleton_self bB⟩)
        refine ⟨IsLocalRing.residue S (Ring.DirectLimit.of G
            (fun i j h ↦ (f i j h).toRingHom) idx1 x1), ?_⟩
        rw [frobenius_def, ← map_pow, ← map_pow]
        have hx1_pow : x1 ^ p = algebraMap R (G idx1) (a bB) := by
          have hrel : (MvPolynomial.X ⟨bB, Finset.mem_singleton_self bB⟩ :
              MvPolynomial ({bB} : Finset B) R) ^ (p ^ 1) - MvPolynomial.C (a bB) ∈
              stageIdeal (R := R) p a {bB} 1 :=
            Ideal.subset_span ⟨⟨bB, Finset.mem_singleton_self bB⟩, rfl⟩
          rw [pow_one] at hrel
          have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrel
          rw [map_sub, map_pow] at h0
          exact sub_eq_zero.mp h0
        rw [hx1_pow, ringDirectLimit_of_algebraMap G f idx1 (a bB),
          ← IsLocalRing.ResidueField.map_residue, ha bB]
      · -- Element `c ∈ k^p`: `c = y^p`, so `resMap c = (resMap y)^p ∈ P`!
        obtain ⟨y, hy⟩ := c.property
        refine ⟨resMap y, ?_⟩
        rw [frobenius_def, ← map_pow, ← frobenius_def, hy]
        rfl
    · rw [map_add, map_add]
      exact P.add_mem h₁ h₂
    · rw [map_mul, map_mul]
      refine P.mul_mem h₁ ?_
      -- Variable `X b` at stage `(F, n)` equals `(X b)^p` at stage `(F, n + 1)`!
      let j : PerfIdx (R := R) B := (i.1, i.2 + 1)
      have hij : i ≤ j := ⟨Finset.Subset.refl _, Nat.le_succ i.2⟩
      let xj : G j := Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2) (MvPolynomial.X b)
      refine ⟨IsLocalRing.residue S (Ring.DirectLimit.of G
          (fun i j h ↦ (f i j h).toRingHom) j xj), ?_⟩
      rw [frobenius_def, ← map_pow, ← map_pow]
      have hstep : f i j hij
          (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.X b)) =
          xj ^ p := by
        simpa [f, j, xj, Nat.add_sub_cancel_left, pow_one] using stageTrans_mk_X (R := R) p a hij b
      change IsLocalRing.residue S (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j
          (xj ^ p)) =
        IsLocalRing.residue S (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
          (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.X b)))
      rw [← hstep]
      congr 1
      exact Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hij _
  -- Step 5: Complete `S` at `maximalIdeal S` to obtain `R'`.
  let R' : Type u := AdicCompletion (maximalIdeal S) S
  have hfg_S : (maximalIdeal S).FG := by
    rw [hmax_S]
    exact Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal R)) _
  have hNoeth_R' : IsNoetherianRing R' := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hfg_S
  have hLoc_R' : IsLocalRing R' := AdicCompletion.isLocalRing_of_fg hfg_S
  have hComp_R' : IsAdicComplete (maximalIdeal R') R' := AdicCompletion.isAdicComplete_of_fg hfg_S
  have hmax_R' : maximalIdeal R' = (maximalIdeal S).map (algebraMap S R') :=
    AdicCompletion.maximalIdeal_eq_map_of_fg hfg_S
  let _ : Algebra R R' := Algebra.compHom R' (algebraMap R S)
  have htower : IsScalarTower R S R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hmax_R_R' : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R' := by
    rw [hmax_R', IsScalarTower.algebraMap_eq R S R', ← Ideal.map_map]
    exact congrArg (Ideal.map (algebraMap S R')) hmax_S.symm
  -- Flatness of `R → R'` via `Module.Flat.of_forall_flat_quotient_pow`.
  have hFlat_R' : Module.Flat R R' := by
    refine Module.Flat.of_forall_flat_quotient_pow (S := R') (I := maximalIdeal R) ?_ fun m ↦ ?_
    · have := AdicCompletion.isAdicComplete_self (maximalIdeal S) hfg_S
      rw [hmax_R_R', hmax_R']
      exact IsAdicComplete.le_jacobson _
    · set P := maximalIdeal R ^ m
      have hP {T : Type u} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
          (P • ⊤ : Submodule R T) =
            ((maximalIdeal S ^ m).map (algebraMap S T)).restrictScalars R := by
        rw [Ideal.smul_top_eq_map, hmax_S, ← Ideal.map_pow, Ideal.map_map,
          ← IsScalarTower.algebraMap_eq]
      let e : (R' ⧸ (P • ⊤ : Submodule R R')) ≃ₗ[R] S ⧸ (P • ⊤ : Submodule R S) :=
        (Submodule.quotEquivOfEq _ _ hP ≪≫ₗ
          Submodule.Quotient.restrictScalarsEquiv R _ ≪≫ₗ
          (AdicCompletion.quotientMapPowAlgEquiv hfg_S m).toLinearEquiv.restrictScalars R) ≪≫ₗ
        (Submodule.quotEquivOfEq _ _ (by rw [hP, Algebra.algebraMap_self, Ideal.map_id]) ≪≫ₗ
          Submodule.Quotient.restrictScalarsEquiv R _).symm
      exact .of_linearEquiv (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  have hLocHom_R' : IsLocalHom (algebraMap R R') :=
    ((IsLocalRing.local_hom_tfae (algebraMap R R')).out 1 3).mpr hmax_R_R'.le
  have hFF_R' : Module.FaithfullyFlat R R' := .of_flat_of_isLocalHom
  let resEquiv : ResidueField R' ≃+* ResidueField S :=
    (Ideal.quotEquivOfEq
      (hmax_R'.trans
        (congrArg (Ideal.map (algebraMap S R')) (pow_one (maximalIdeal S)).symm))).trans
      ((AdicCompletion.quotientMapPowAlgEquiv hfg_S 1).toRingEquiv.trans
        (Ideal.quotEquivOfEq (pow_one (maximalIdeal S))))
  have hCharP_R' : CharP (ResidueField R') p :=
    (RingHom.charP_iff_charP resEquiv.toRingHom p).mpr hCharP_S
  have hPerf_R' : PerfectRing (ResidueField R') p := by
    refine PerfectRing.ofSurjective (ResidueField R') p fun y ↦ ?_
    obtain ⟨w, hw⟩ := hPerf_S.bijective_frobenius.2 (resEquiv y)
    refine ⟨resEquiv.symm w, ?_⟩
    apply resEquiv.injective
    rw [frobenius_def, map_pow, RingEquiv.apply_symm_apply]
    exact hw
  exact ⟨R', inferInstance, hLoc_R', hNoeth_R', hComp_R', inferInstance, hFF_R',
    hCharP_R', hPerf_R', hmax_R_R'⟩

/-- **Residue Field Perfection Theorem**: every regular local ring `R` of mixed
characteristic `(0, p)` admits a faithfully flat complete regular local `R`-algebra `R'` in the
same universe with `(maximalIdeal R).map _ = maximalIdeal R'`, `CharZero R'`,
`CharP (ResidueField R') p`, and `PerfectRing (ResidueField R') p`. -/
theorem exists_faithfullyFlat_perfectResidueField
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [CharZero R] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsRegularLocalRing R')
      (_ : IsAdicComplete (maximalIdeal R') R') (_ : CharZero R')
      (_ : Algebra R R') (_ : Module.FaithfullyFlat R R')
      (_ : CharP (ResidueField R') p),
      PerfectRing (ResidueField R') p ∧
        (maximalIdeal R).map (algebraMap R R') = maximalIdeal R' := by
  obtain ⟨R', _, _, _, hComp_R', _, hFF_R', hCharP_R', hPerf_R', hmax_R_R'⟩ :=
    exists_faithfullyFlat_perfectResidueField_of_local (R := R) p
  have hReg_R' : IsRegularLocalRing R' :=
    TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq hmax_R_R'
  have hinj_R' : Function.Injective (algebraMap R R') :=
    FaithfulSMul.algebraMap_injective R R'
  have hCharZero_R' : CharZero R' :=
    ⟨fun a b h ↦ Nat.cast_injective (hinj_R' (by simpa only [map_natCast] using h))⟩
  exact ⟨R', inferInstance, hReg_R', hComp_R', hCharZero_R', inferInstance, hFF_R',
    hCharP_R', hPerf_R', hmax_R_R'⟩

end LocalPerfection

end DirectSummand
