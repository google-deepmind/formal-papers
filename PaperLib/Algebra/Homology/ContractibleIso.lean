module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Square-Zero Null-Homotopies and Classification of Contractible Complexes

This module establishes the one-step square-zero normalization of contracting null-homotopies in
any preadditive category, the induced orthogonal idempotent biproduct splitting of each term of a
contractible complex in an abelian category, and the classification of contractible complexes up
to isomorphism by the isomorphism classes of the images of their differentials:

- **One-step square-zero normalization**: For any complex $K$ in a preadditive category and any
  null-homotopy $H : \mathrm{Homotopy}(\mathrm{id}_K, 0)$, the differential satisfies
  $d \circ H \circ d = d$ (`PaperLib.Homotopy.d_comp_hom_comp_d`), so replacing $H$ by
  $h = H \circ d \circ H$ produces a contracting null-homotopy (`PaperLib.Homotopy.squareZero`)
  satisfying $h \circ d \circ h = h$ and $h \circ h = 0$
  (`PaperLib.Homotopy.squareZero_hom_comp_hom`).
- **Termwise biproduct splitting**: In an abelian category, a square-zero contracting homotopy
  splits every term $A_k$ of a contractible complex $A$ as the binary biproduct of the outgoing
  and incoming differential images
  $\mathrm{im}(d_{k, \mathrm{next}(k)}) \oplus \mathrm{im}(d_{\mathrm{prev}(k), k})$
  (`PaperLib.HomologicalComplex.contractibleTermIso`).
- **Classification of contractible complexes**: Any isomorphism of complexes induces isomorphisms
  between corresponding differential images (`PaperLib.HomologicalComplex.isoImageDOfIso`), and
  conversely any family of isomorphisms between differential images along shape relations lifts to
  an explicit isomorphism between contractible complexes
  (`PaperLib.HomologicalComplex.contractibleIso`), yielding the complete isomorphism criterion
  `PaperLib.HomologicalComplex.nonempty_iso_of_contractible_iff`.
- **Nontrivial witnesses**: Explicit contractible complexes in
  $\mathrm{ChainComplex}(\mathrm{Mod}_{\mathbb{Z}}, \mathbb{N})$ exhibiting both isomorphic
  distinct contractible complexes with nontrivial differential image and non-isomorphic
  contractible complexes.

## Main definitions

- `PaperLib.Homotopy.squareZero`: one-step square-zero normalization
  $H_{i,j} \circ d_{j,i} \circ H_{i,j}$ of a contracting null-homotopy $H$.
- `PaperLib.HomologicalComplex.contractibleTermIso`: canonical biproduct decomposition
  $A_k \cong \mathrm{im}(d_{k, \mathrm{next}(k)}) \oplus \mathrm{im}(d_{\mathrm{prev}(k), k})$ for
  a contractible complex $A$ in an abelian category.
- `PaperLib.HomologicalComplex.isoImageDOfIso`: isomorphism $\mathrm{im}(A.d_{i,j}) \cong
  \mathrm{im}(B.d_{i,j})$ induced by an isomorphism of complexes $A \cong B$.
- `PaperLib.HomologicalComplex.contractibleIso`: explicit isomorphism $A \cong B$ between
  contractible complexes assembled from isomorphisms on differential images.
- `PaperLib.HomologicalComplex.homotopyDoubleIdZeroInt`,
  `PaperLib.HomologicalComplex.homotopyDoubleNegIdZeroInt`,
  `PaperLib.HomologicalComplex.homotopyZeroComplexInt`,
  `PaperLib.HomologicalComplex.contractibleDoubleIdIsoNegIdInt`: explicit contracting homotopies
  and isomorphism witness among chain complexes over $\mathbb{Z}$.

## Main results

- `PaperLib.Homotopy.d_comp_hom_comp_d`: regular-element identity
  $d_{i,j} \circ H_{j,i} \circ d_{i,j} = d_{i,j}$ for a contracting null-homotopy $H$.
- `PaperLib.Homotopy.squareZero_hom_comp_d_comp_squareZero_hom` and
  `PaperLib.Homotopy.squareZero_hom_comp_hom`: generalized inverse and square-zero identities for
  `PaperLib.Homotopy.squareZero`.
- `PaperLib.HomologicalComplex.contractibleTermIso_inv_comp_d_next` and
  `PaperLib.HomologicalComplex.d_prev_comp_contractibleTermIso_hom`: differential compatibility
  with the biproduct splitting.
- `PaperLib.HomologicalComplex.isoImageDOfIso_contractibleIso`: `contractibleIso` induces the
  prescribed isomorphisms on differential images.
- `PaperLib.HomologicalComplex.nonempty_iso_of_contractible_iff`: two contractible complexes in an
  abelian category are isomorphic if and only if their differential images are degreewise
  isomorphic.
- `PaperLib.HomologicalComplex.double_id_ne_double_neg_id_int` and
  `PaperLib.HomologicalComplex.not_nonempty_double_id_int_iso_zero`: nontrivial positive and
  negative isomorphism witnesses among contractible chain complexes over $\mathbb{Z}$.

## References

- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  DOI `10.1017/cbo9781139644136`.
- S. I. Gelfand and Y. I. Manin, *Methods of Homological Algebra*, Springer-Verlag, Berlin, 2003,
  DOI `10.1007/978-3-662-12492-5`.
- J. J. Rotman, *An Introduction to Homological Algebra*, Springer, New York, 2008,
  DOI `10.1007/b98977`.
- S. Mac Lane, *Homology*, Springer-Verlag, Berlin, 1963,
  DOI `10.1007/978-3-642-62029-4`.
- P. J. Hilton and U. Stammbach, *A Course in Homological Algebra*, Springer, New York, 1997,
  DOI `10.1007/978-1-4419-8566-8`.
* Wajid Mannan, *Homotopy types of truncated projective resolutions*, arXiv:2308.11871 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Category Limits ZeroObject

namespace PaperLib

namespace Homotopy

open _root_.Homotopy

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K : _root_.HomologicalComplex C c} (H : _root_.Homotopy (𝟙 K) 0)

/-- For a contracting null-homotopy $H$ of $\mathrm{id}_K$, every differential $d_{i,j}$ satisfies
the von Neumann regularity identity $d_{i,j} \circ H_{j,i} \circ d_{i,j} = d_{i,j}$. -/
@[reassoc]
theorem d_comp_hom_comp_d (i j : ι) : K.d i j ≫ H.hom j i ≫ K.d i j = K.d i j := by
  by_cases hij : c.Rel i j
  · have hcomm : 𝟙 (K.X i) ≫ K.d i j = (dNext i H.hom + prevD i H.hom + 0) ≫ K.d i j := by
      simpa using H.comm i =≫ K.d i j
    have hprev : prevD i H.hom ≫ K.d i j = 0 := by
      simp [prevD]
    rw [id_comp, add_zero, Preadditive.add_comp, dNext_eq H.hom hij, assoc, hprev,
      add_zero] at hcomm
    exact hcomm.symm
  · simp [K.shape i j hij]

/-- One-step square-zero normalization of a contracting null-homotopy $H$ of $\mathrm{id}_K$,
with components $(H \circ d \circ H)_{i,j} = H_{i,j} \circ d_{j,i} \circ H_{i,j}$. -/
def squareZero (H : _root_.Homotopy (𝟙 K) 0) : _root_.Homotopy (𝟙 K) 0 where
  hom i j := H.hom i j ≫ K.d j i ≫ H.hom i j
  zero i j hij := by rw [H.zero i j hij, zero_comp]
  comm i := by
    have hd : dNext i (fun a b ↦ H.hom a b ≫ K.d b a ≫ H.hom a b) = dNext i H.hom := by
      simp only [dNext, AddMonoidHom.mk'_apply, d_comp_hom_comp_d_assoc H]
    have hp : prevD i (fun a b ↦ H.hom a b ≫ K.d b a ≫ H.hom a b) = prevD i H.hom := by
      simp only [prevD, AddMonoidHom.mk'_apply, assoc, d_comp_hom_comp_d H]
    rw [hd, hp, ← H.comm i]

/-- Definitional formula for the components of `PaperLib.Homotopy.squareZero`. -/
theorem squareZero_hom_def (i j : ι) :
    (squareZero H).hom i j = H.hom i j ≫ K.d j i ≫ H.hom i j := by
  rfl

/-- `dNext` is invariant under passing from $H$ to `PaperLib.Homotopy.squareZero H`. -/
theorem dNext_squareZero (i : ι) : dNext i (squareZero H).hom = dNext i H.hom := by
  simp only [dNext, AddMonoidHom.mk'_apply, squareZero_hom_def, d_comp_hom_comp_d_assoc H]

/-- `prevD` is invariant under passing from $H$ to `PaperLib.Homotopy.squareZero H`. -/
theorem prevD_squareZero (i : ι) : prevD i (squareZero H).hom = prevD i H.hom := by
  simp only [prevD, AddMonoidHom.mk'_apply, squareZero_hom_def, assoc, d_comp_hom_comp_d H]

/-- Normal-form `dFrom ≫ fromNext` invariance under `PaperLib.Homotopy.squareZero`. -/
@[reassoc (attr := simp)]
theorem dFrom_comp_fromNext_squareZero (i : ι) :
    K.dFrom i ≫ fromNext i (squareZero H).hom = K.dFrom i ≫ fromNext i H.hom :=
  dNext_squareZero H i

/-- Normal-form `toPrev ≫ dTo` invariance under `PaperLib.Homotopy.squareZero`. -/
@[reassoc (attr := simp)]
theorem toPrev_squareZero_comp_dTo (i : ι) :
    toPrev i (squareZero H).hom ≫ K.dTo i = toPrev i H.hom ≫ K.dTo i :=
  prevD_squareZero H i

/-- `PaperLib.Homotopy.squareZero H` is a generalized inverse of the differential:
$h \circ d \circ h = h$. -/
@[reassoc (attr := simp)]
theorem squareZero_hom_comp_d_comp_squareZero_hom (i j : ι) :
    (squareZero H).hom i j ≫ K.d j i ≫ (squareZero H).hom i j = (squareZero H).hom i j := by
  simp only [squareZero_hom_def, assoc, d_comp_hom_comp_d_assoc H]

/-- Consecutive components of `PaperLib.Homotopy.squareZero H` compose to zero:
$h_{i,j} \circ h_{j,k} = 0$. -/
@[reassoc (attr := simp)]
theorem squareZero_hom_comp_hom (i j k : ι) :
    (squareZero H).hom i j ≫ (squareZero H).hom j k = 0 := by
  by_cases hji : c.Rel j i
  · by_cases hkj : c.Rel k j
    · let P : K.X j ⟶ K.X j := K.d j i ≫ H.hom i j
      let Q : K.X j ⟶ K.X j := H.hom j k ≫ K.d k j
      have hPP : P ≫ P = P := by
        simp only [P, assoc, d_comp_hom_comp_d_assoc H]
      have hPQ_sum : P + Q = 𝟙 (K.X j) := by
        have hcomm := H.comm j
        rw [_root_.HomologicalComplex.id_f, _root_.HomologicalComplex.zero_f, add_zero,
          dNext_eq H.hom hji, prevD_eq H.hom hkj] at hcomm
        exact hcomm.symm
      have hQ : Q = 𝟙 (K.X j) - P := eq_sub_of_add_eq' hPQ_sum
      have hPQ : P ≫ Q = 0 := by
        rw [hQ, Preadditive.comp_sub, comp_id, hPP, sub_self]
      calc
        (squareZero H).hom i j ≫ (squareZero H).hom j k
            = H.hom i j ≫ (P ≫ Q) ≫ H.hom j k := by
              simp only [squareZero_hom_def, P, Q, assoc]
        _ = 0 := by rw [hPQ, zero_comp, comp_zero]
    · rw [(squareZero H).zero j k hkj, comp_zero]
  · rw [(squareZero H).zero i j hji, zero_comp]

end Preadditive

end Homotopy

namespace HomologicalComplex

open _root_.HomologicalComplex _root_.Homotopy PaperLib.Homotopy

section Abelian

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- For any contracting null-homotopy $H$ of $\mathrm{id}_A$, the composite
$\iota_{\mathrm{im}(d_{i,j})} \circ H_{j,i} \circ \pi_{\mathrm{im}(d_{i,j})}$ is the identity on
$\mathrm{im}(d_{i,j})$. -/
@[reassoc]
theorem image_ι_comp_hom_comp_factorThruImage {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (i j : ι) :
    Limits.image.ι (A.d i j) ≫ H.hom j i ≫ Limits.factorThruImage (A.d i j) =
      𝟙 (Limits.image (A.d i j)) := by
  rw [← cancel_epi (Limits.factorThruImage (A.d i j)), ← cancel_mono (Limits.image.ι (A.d i j))]
  simp only [assoc, Limits.image.fac_assoc, Limits.image.fac, id_comp, d_comp_hom_comp_d H]

/-- In an abelian category, the image inclusion of $d_{i,j}$ followed by the projection onto the
image of $d_{j,k}$ vanishes because $d_{i,j} \circ d_{j,k} = 0$. -/
@[reassoc (attr := scoped simp)]
theorem image_ι_d_comp_factorThruImage_d (A : _root_.HomologicalComplex C c) (i j k : ι) :
    Limits.image.ι (A.d i j) ≫ Limits.factorThruImage (A.d j k) = 0 := by
  rw [← cancel_epi (Limits.factorThruImage (A.d i j)), ← cancel_mono (Limits.image.ι (A.d j k))]
  simp

/-- Orthogonality of the outgoing section and incoming retraction induced by
`PaperLib.Homotopy.squareZero H`. -/
@[reassoc]
theorem image_ι_comp_squareZero_comp_factorThruImage_eq_zero {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (i j k : ι) :
    (Limits.image.ι (A.d j i) ≫ (squareZero H).hom i j) ≫
      ((squareZero H).hom j k ≫ Limits.factorThruImage (A.d k j)) = 0 := by
  simp

/-- Decomposition of $\mathrm{id}_{A_k}$ into orthogonal idempotents factoring through
$\mathrm{im}(d_{k, \mathrm{next}(k)})$ and $\mathrm{im}(d_{\mathrm{prev}(k), k})$. -/
theorem factorThruImage_comp_squareZero_add_squareZero_comp_image_ι
    {A : _root_.HomologicalComplex C c} (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    Limits.factorThruImage (A.d k (c.next k)) ≫
        (Limits.image.ι (A.d k (c.next k)) ≫ (squareZero H).hom (c.next k) k) +
      ((squareZero H).hom k (c.prev k) ≫ Limits.factorThruImage (A.d (c.prev k) k)) ≫
        Limits.image.ι (A.d (c.prev k) k) =
      𝟙 (A.X k) := by
  have hcomm := (squareZero H).comm k
  rw [id_f, zero_f, add_zero] at hcomm
  simpa [dNext, prevD] using hcomm.symm

/-- Canonical binary biproduct splitting of the degree-$k$ term of a contractible complex $A$ in an
abelian category into outgoing and incoming differential images:
$A_k \cong \mathrm{im}(d_{k, \mathrm{next}(k)}) \oplus \mathrm{im}(d_{\mathrm{prev}(k), k})$. -/
noncomputable def contractibleTermIso {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    A.X k ≅ Limits.image (A.d k (c.next k)) ⊞ Limits.image (A.d (c.prev k) k) where
  hom := biprod.lift (Limits.factorThruImage (A.d k (c.next k)))
    ((squareZero H).hom k (c.prev k) ≫ Limits.factorThruImage (A.d (c.prev k) k))
  inv := biprod.desc
    (Limits.image.ι (A.d k (c.next k)) ≫ (squareZero H).hom (c.next k) k)
    (Limits.image.ι (A.d (c.prev k) k))
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact factorThruImage_comp_squareZero_add_squareZero_comp_image_ι H k
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_
    · simp only [assoc, biprod.inl_desc_assoc, biprod.lift_fst, id_comp, biprod.inl_fst]
      exact image_ι_comp_hom_comp_factorThruImage (squareZero H) k (c.next k)
    · simp
    · simp
    · simp only [assoc, biprod.inr_desc_assoc, biprod.lift_snd, id_comp, biprod.inr_snd]
      exact image_ι_comp_hom_comp_factorThruImage (squareZero H) (c.prev k) k

/-- Definitional formula for `(PaperLib.HomologicalComplex.contractibleTermIso H k).hom`. -/
theorem contractibleTermIso_hom_def {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    (contractibleTermIso H k).hom =
      biprod.lift (Limits.factorThruImage (A.d k (c.next k)))
        ((squareZero H).hom k (c.prev k) ≫ Limits.factorThruImage (A.d (c.prev k) k)) := by
  rfl

/-- Definitional formula for `(PaperLib.HomologicalComplex.contractibleTermIso H k).inv`. -/
theorem contractibleTermIso_inv_def {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    (contractibleTermIso H k).inv =
      biprod.desc
        (Limits.image.ι (A.d k (c.next k)) ≫ (squareZero H).hom (c.next k) k)
        (Limits.image.ι (A.d (c.prev k) k)) := by
  rfl

/-- First biproduct projection of `(PaperLib.HomologicalComplex.contractibleTermIso H k).hom`. -/
@[reassoc (attr := simp)]
theorem contractibleTermIso_hom_fst {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    (contractibleTermIso H k).hom ≫ biprod.fst = Limits.factorThruImage (A.d k (c.next k)) := by
  simp [contractibleTermIso_hom_def]

/-- Second biproduct projection of `(PaperLib.HomologicalComplex.contractibleTermIso H k).hom`. -/
@[reassoc (attr := simp)]
theorem contractibleTermIso_hom_snd {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    (contractibleTermIso H k).hom ≫ biprod.snd =
      (squareZero H).hom k (c.prev k) ≫ Limits.factorThruImage (A.d (c.prev k) k) := by
  simp [contractibleTermIso_hom_def]

/-- First biproduct inclusion composed with
`(PaperLib.HomologicalComplex.contractibleTermIso H k).inv`. -/
@[reassoc (attr := simp)]
theorem inl_contractibleTermIso_inv {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    biprod.inl ≫ (contractibleTermIso H k).inv =
      Limits.image.ι (A.d k (c.next k)) ≫ (squareZero H).hom (c.next k) k := by
  simp [contractibleTermIso_inv_def]

/-- Second biproduct inclusion composed with
`(PaperLib.HomologicalComplex.contractibleTermIso H k).inv`. -/
@[reassoc (attr := simp)]
theorem inr_contractibleTermIso_inv {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    biprod.inr ≫ (contractibleTermIso H k).inv = Limits.image.ι (A.d (c.prev k) k) := by
  simp [contractibleTermIso_inv_def]

/-- Under `PaperLib.HomologicalComplex.contractibleTermIso`, the outgoing differential
$d_{k, \mathrm{next}(k)}$ on the biproduct is projection onto the first summand followed by image
inclusion. -/
@[reassoc (attr := simp)]
theorem contractibleTermIso_inv_comp_d_next {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (k : ι) :
    (contractibleTermIso H k).inv ≫ A.d k (c.next k) =
      biprod.fst ≫ Limits.image.ι (A.d k (c.next k)) := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [inl_contractibleTermIso_inv_assoc, biprod.inl_fst_assoc,
      ← cancel_epi (Limits.factorThruImage (A.d k (c.next k)))]
    simp only [Limits.image.fac_assoc, Limits.image.fac, d_comp_hom_comp_d (squareZero H)]
  · rw [inr_contractibleTermIso_inv_assoc, biprod.inr_fst_assoc, zero_comp,
      ← cancel_epi (Limits.factorThruImage (A.d (c.prev k) k))]
    simp

/-- Under `PaperLib.HomologicalComplex.contractibleTermIso`, the incoming differential
$d_{\mathrm{prev}(l), l}$ followed by the biproduct isomorphism is factorization through the image
followed by the second inclusion. -/
@[reassoc (attr := simp)]
theorem d_prev_comp_contractibleTermIso_hom {A : _root_.HomologicalComplex C c}
    (H : _root_.Homotopy (𝟙 A) 0) (l : ι) :
    A.d (c.prev l) l ≫ (contractibleTermIso H l).hom =
      Limits.factorThruImage (A.d (c.prev l) l) ≫ biprod.inr := by
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [assoc, contractibleTermIso_hom_fst, assoc, biprod.inr_fst, comp_zero,
      ← Limits.image.fac (A.d (c.prev l) l), assoc, image_ι_d_comp_factorThruImage_d, comp_zero]
  · rw [assoc, contractibleTermIso_hom_snd, assoc, biprod.inr_snd, comp_id,
      ← cancel_mono (Limits.image.ι (A.d (c.prev l) l))]
    simp only [assoc, Limits.image.fac, d_comp_hom_comp_d (squareZero H)]

/-- Any isomorphism $e : A \cong B$ of homological complexes in an abelian category induces an
isomorphism $\mathrm{im}(A.d_{i,j}) \cong \mathrm{im}(B.d_{i,j})$ on differential images in every
bidegree $(i, j)$. -/
noncomputable def isoImageDOfIso {A B : _root_.HomologicalComplex C c} (e : A ≅ B) (i j : ι) :
    Limits.image (A.d i j) ≅ Limits.image (B.d i j) :=
  Limits.im.mapIso (Arrow.isoMk' (A.d i j) (B.d i j) (Hom.isoApp e i) (Hom.isoApp e j)
    (e.hom.comm i j))

/-- Definitional formula for `PaperLib.HomologicalComplex.isoImageDOfIso` via
`Limits.im.mapIso`. -/
theorem isoImageDOfIso_def {A B : _root_.HomologicalComplex C c} (e : A ≅ B) (i j : ι) :
    isoImageDOfIso e i j =
      Limits.im.mapIso (Arrow.isoMk' (A.d i j) (B.d i j) (Hom.isoApp e i) (Hom.isoApp e j)
        (e.hom.comm i j)) := by rfl

/-- Compatibility of `(isoImageDOfIso e i j).hom` with image inclusions. -/
@[reassoc (attr := simp)]
theorem isoImageDOfIso_hom_comp_ι {A B : _root_.HomologicalComplex C c} (e : A ≅ B) (i j : ι) :
    (isoImageDOfIso e i j).hom ≫ Limits.image.ι (B.d i j) =
      Limits.image.ι (A.d i j) ≫ e.hom.f j :=
  Limits.image.map_ι _

/-- Compatibility of `(isoImageDOfIso e i j).hom` with `Limits.factorThruImage`. -/
@[reassoc (attr := simp)]
theorem factorThruImage_comp_isoImageDOfIso_hom {A B : _root_.HomologicalComplex C c}
    (e : A ≅ B) (i j : ι) :
    Limits.factorThruImage (A.d i j) ≫ (isoImageDOfIso e i j).hom =
      e.hom.f i ≫ Limits.factorThruImage (B.d i j) := by
  rw [← cancel_mono (Limits.image.ι (B.d i j))]; simp

/-- Compatibility of `(isoImageDOfIso e i j).inv` with image inclusions. -/
@[reassoc (attr := simp)]
theorem isoImageDOfIso_inv_comp_ι {A B : _root_.HomologicalComplex C c} (e : A ≅ B) (i j : ι) :
    (isoImageDOfIso e i j).inv ≫ Limits.image.ι (A.d i j) =
      Limits.image.ι (B.d i j) ≫ e.inv.f j :=
  Limits.image.map_ι _

/-- Definitional formula for `(isoImageDOfIso e i j).hom` via `Limits.image.map`. -/
theorem isoImageDOfIso_hom_def {A B : _root_.HomologicalComplex C c} (e : A ≅ B) (i j : ι) :
    (isoImageDOfIso e i j).hom =
      Limits.image.map (Arrow.homMk' (e.hom.f i) (e.hom.f j) (e.hom.comm i j) :
        Arrow.mk (A.d i j) ⟶ Arrow.mk (B.d i j)) := by
  rw [← cancel_mono (Limits.image.ι (B.d i j)), isoImageDOfIso_hom_comp_ι]
  symm; exact Limits.image.map_ι _

/-- Definitional formula for `(isoImageDOfIso e i j).inv` via `Limits.image.map`. -/
theorem isoImageDOfIso_inv_def {A B : _root_.HomologicalComplex C c} (e : A ≅ B) (i j : ι) :
    (isoImageDOfIso e i j).inv =
      Limits.image.map (Arrow.homMk' (e.inv.f i) (e.inv.f j) (e.inv.comm i j) :
        Arrow.mk (B.d i j) ⟶ Arrow.mk (A.d i j)) := by
  rw [← cancel_mono (Limits.image.ι (A.d i j)), isoImageDOfIso_inv_comp_ι]
  symm; exact Limits.image.map_ι _

/-- Compatibility of `(isoImageDOfIso e i j).inv` with `Limits.factorThruImage`. -/
@[reassoc (attr := simp)]
theorem factorThruImage_comp_isoImageDOfIso_inv {A B : _root_.HomologicalComplex C c}
    (e : A ≅ B) (i j : ι) :
    Limits.factorThruImage (B.d i j) ≫ (isoImageDOfIso e i j).inv =
      e.inv.f i ≫ Limits.factorThruImage (A.d i j) := by
  rw [← cancel_mono (Limits.image.ι (A.d i j))]
  simp

/-- `PaperLib.HomologicalComplex.isoImageDOfIso` maps `Iso.refl` to `Iso.refl`. -/
@[simp]
theorem isoImageDOfIso_refl (A : _root_.HomologicalComplex C c) (i j : ι) :
    isoImageDOfIso (Iso.refl A) i j = Iso.refl (Limits.image (A.d i j)) := by
  ext
  rw [← cancel_mono (Limits.image.ι (A.d i j))]
  simp

/-- `PaperLib.HomologicalComplex.isoImageDOfIso` preserves composition of complex
isomorphisms. -/
@[simp]
theorem isoImageDOfIso_trans {A B D : _root_.HomologicalComplex C c} (e₁ : A ≅ B) (e₂ : B ≅ D)
    (i j : ι) :
    isoImageDOfIso (e₁ ≪≫ e₂) i j = isoImageDOfIso e₁ i j ≪≫ isoImageDOfIso e₂ i j := by
  ext
  rw [← cancel_mono (Limits.image.ι (D.d i j))]
  simp

/-- `PaperLib.HomologicalComplex.isoImageDOfIso` commutes with `.symm`. -/
@[simp]
theorem isoImageDOfIso_symm {A B : _root_.HomologicalComplex C c} (e : A ≅ B) (i j : ι) :
    isoImageDOfIso e.symm i j = (isoImageDOfIso e i j).symm := by
  ext
  rw [← cancel_mono (Limits.image.ι (A.d i j))]
  simp

private noncomputable def extendImageIso {A B : _root_.HomologicalComplex C c}
    (φ : ∀ i j : ι, c.Rel i j → (Limits.image (A.d i j) ≅ Limits.image (B.d i j)))
    (i j : ι) : Limits.image (A.d i j) ≅ Limits.image (B.d i j) := by
  classical
  exact if hij : c.Rel i j then φ i j hij
  else Limits.imageZero' (A.shape i j hij) ≪≫ (Limits.imageZero' (B.shape i j hij)).symm

private lemma extendImageIso_eq {A B : _root_.HomologicalComplex C c}
    (φ : ∀ i j : ι, c.Rel i j → (Limits.image (A.d i j) ≅ Limits.image (B.d i j)))
    {i j : ι} (hij : c.Rel i j) :
    extendImageIso φ i j = φ i j hij := by
  dsimp only [extendImageIso]
  exact dite_eq_left hij

private lemma extendImageIso_symm {A B : _root_.HomologicalComplex C c}
    (φ : ∀ i j : ι, c.Rel i j → (Limits.image (A.d i j) ≅ Limits.image (B.d i j)))
    (i j : ι) :
    (extendImageIso φ i j).symm = extendImageIso (fun i j hij ↦ (φ i j hij).symm) i j := by
  dsimp only [extendImageIso]
  split_ifs with hij
  · rfl
  · ext
    exact ((Limits.isZero_zero C).of_iso (Limits.imageZero' (A.shape i j hij))).eq_of_tgt _ _

private noncomputable def contractibleComponentIso {A B : _root_.HomologicalComplex C c}
    (HA : _root_.Homotopy (𝟙 A) 0) (HB : _root_.Homotopy (𝟙 B) 0)
    (φ : ∀ i j : ι, c.Rel i j → (Limits.image (A.d i j) ≅ Limits.image (B.d i j)))
    (k : ι) : A.X k ≅ B.X k :=
  contractibleTermIso HA k ≪≫
    biprod.mapIso (extendImageIso φ k (c.next k)) (extendImageIso φ (c.prev k) k) ≪≫
    (contractibleTermIso HB k).symm

private lemma contractibleComponentIso_hom_comp_d {A B : _root_.HomologicalComplex C c}
    (HA : _root_.Homotopy (𝟙 A) 0) (HB : _root_.Homotopy (𝟙 B) 0)
    (φ : ∀ i j : ι, c.Rel i j → (Limits.image (A.d i j) ≅ Limits.image (B.d i j)))
    (k l : ι) (hkl : c.Rel k l) :
    (contractibleComponentIso HA HB φ k).hom ≫ B.d k l =
      Limits.factorThruImage (A.d k l) ≫ (φ k l hkl).hom ≫ Limits.image.ι (B.d k l) := by
  obtain rfl := (c.next_eq' hkl).symm
  simp [contractibleComponentIso, extendImageIso_eq φ hkl]

private lemma d_comp_contractibleComponentIso_hom {A B : _root_.HomologicalComplex C c}
    (HA : _root_.Homotopy (𝟙 A) 0) (HB : _root_.Homotopy (𝟙 B) 0)
    (φ : ∀ i j : ι, c.Rel i j → (Limits.image (A.d i j) ≅ Limits.image (B.d i j)))
    (k l : ι) (hkl : c.Rel k l) :
    A.d k l ≫ (contractibleComponentIso HA HB φ l).hom =
      Limits.factorThruImage (A.d k l) ≫ (φ k l hkl).hom ≫ Limits.image.ι (B.d k l) := by
  obtain rfl := (c.prev_eq' hkl).symm
  simp [contractibleComponentIso, extendImageIso_eq φ hkl]

section ContractibleIso

variable {A B : _root_.HomologicalComplex C c} (HA : _root_.Homotopy (𝟙 A) 0)
  (HB : _root_.Homotopy (𝟙 B) 0)
  (φ : ∀ i j : ι, c.Rel i j → (Limits.image (A.d i j) ≅ Limits.image (B.d i j)))

/-- Explicit isomorphism $A \cong B$ between two contractible complexes in an abelian category,
assembled from a family of isomorphisms $\varphi_{i,j} : \mathrm{im}(A.d_{i,j}) \cong
\mathrm{im}(B.d_{i,j})$ for all $c.\mathrm{Rel}\ i\ j$ via their termwise biproduct splittings. -/
noncomputable def contractibleIso : A ≅ B :=
  Hom.isoOfComponents (contractibleComponentIso HA HB φ) fun k l hkl ↦
    (contractibleComponentIso_hom_comp_d HA HB φ k l hkl).trans
      (d_comp_contractibleComponentIso_hom HA HB φ k l hkl).symm

/-- Inverting `PaperLib.HomologicalComplex.contractibleIso HA HB φ` swaps `(HA, HB)` and inverts
each image isomorphism. -/
@[simp]
theorem contractibleIso_symm :
    (contractibleIso HA HB φ).symm = contractibleIso HB HA (fun i j hij ↦ (φ i j hij).symm) := by
  ext k; simp [contractibleIso, contractibleComponentIso, ← extendImageIso_symm]

/-- Formula for `(contractibleIso HA HB φ).inv` via the dual `contractibleIso`. -/
theorem contractibleIso_inv_def :
    (contractibleIso HA HB φ).inv = (contractibleIso HB HA (fun i j hij ↦ (φ i j hij).symm)).hom :=
  congrArg Iso.hom (contractibleIso_symm HA HB φ)

/-- When both outgoing and incoming shape relations hold at degree `k`,
`(contractibleIso HA HB φ).hom.f k` is `biprod.map` of `φ` conjugated by `contractibleTermIso`. -/
theorem contractibleIso_hom_f_of_rel (k : ι) (hk_next : c.Rel k (c.next k))
    (hk_prev : c.Rel (c.prev k) k) :
    (contractibleIso HA HB φ).hom.f k =
      (contractibleTermIso HA k).hom ≫
        biprod.map (φ k (c.next k) hk_next).hom (φ (c.prev k) k hk_prev).hom ≫
        (contractibleTermIso HB k).inv := by
  simp [contractibleIso, contractibleComponentIso, extendImageIso_eq φ hk_next,
    extendImageIso_eq φ hk_prev]

/-- When both outgoing and incoming shape relations hold at degree `k`,
`(contractibleIso HA HB φ).inv.f k` is `biprod.map` of `φ⁻¹` conjugated by `contractibleTermIso`. -/
theorem contractibleIso_inv_f_of_rel (k : ι) (hk_next : c.Rel k (c.next k))
    (hk_prev : c.Rel (c.prev k) k) :
    (contractibleIso HA HB φ).inv.f k =
      (contractibleTermIso HB k).hom ≫
        biprod.map (φ k (c.next k) hk_next).inv (φ (c.prev k) k hk_prev).inv ≫
        (contractibleTermIso HA k).inv := by
  rw [contractibleIso_inv_def]; exact contractibleIso_hom_f_of_rel HB HA _ k hk_next hk_prev

/-- Action of `(contractibleIso HA HB φ).hom.f k` on the first summand of `contractibleTermIso`. -/
@[reassoc]
theorem inl_contractibleTermIso_inv_comp_contractibleIso_hom_f (k : ι)
    (hk : c.Rel k (c.next k)) :
    biprod.inl ≫ (contractibleTermIso HA k).inv ≫ (contractibleIso HA HB φ).hom.f k =
      (φ k (c.next k) hk).hom ≫ biprod.inl ≫ (contractibleTermIso HB k).inv := by
  dsimp only [contractibleIso, Hom.isoOfComponents_hom_f, contractibleComponentIso,
    Iso.trans_hom, Iso.symm_hom]
  rw [Iso.inv_hom_id_assoc, biprod.mapIso_hom, biprod.inl_map_assoc, extendImageIso_eq φ hk]

/-- Action of `(contractibleIso HA HB φ).hom.f k` on the second summand of `contractibleTermIso`. -/
@[reassoc]
theorem inr_contractibleTermIso_inv_comp_contractibleIso_hom_f (k : ι)
    (hk : c.Rel (c.prev k) k) :
    biprod.inr ≫ (contractibleTermIso HA k).inv ≫ (contractibleIso HA HB φ).hom.f k =
      (φ (c.prev k) k hk).hom ≫ biprod.inr ≫ (contractibleTermIso HB k).inv := by
  dsimp only [contractibleIso, Hom.isoOfComponents_hom_f, contractibleComponentIso,
    Iso.trans_hom, Iso.symm_hom]
  rw [Iso.inv_hom_id_assoc, biprod.mapIso_hom, biprod.inr_map_assoc, extendImageIso_eq φ hk]

/-- Action of `(contractibleIso HA HB φ).inv.f k` on the first summand of `contractibleTermIso`. -/
@[reassoc]
theorem inl_contractibleTermIso_inv_comp_contractibleIso_inv_f (k : ι)
    (hk : c.Rel k (c.next k)) :
    biprod.inl ≫ (contractibleTermIso HB k).inv ≫ (contractibleIso HA HB φ).inv.f k =
      (φ k (c.next k) hk).inv ≫ biprod.inl ≫ (contractibleTermIso HA k).inv := by
  rw [contractibleIso_inv_def]
  exact inl_contractibleTermIso_inv_comp_contractibleIso_hom_f HB HA _ k hk

/-- Action of `(contractibleIso HA HB φ).inv.f k` on the second summand of `contractibleTermIso`. -/
@[reassoc]
theorem inr_contractibleTermIso_inv_comp_contractibleIso_inv_f (k : ι)
    (hk : c.Rel (c.prev k) k) :
    biprod.inr ≫ (contractibleTermIso HB k).inv ≫ (contractibleIso HA HB φ).inv.f k =
      (φ (c.prev k) k hk).inv ≫ biprod.inr ≫ (contractibleTermIso HA k).inv := by
  rw [contractibleIso_inv_def]
  exact inr_contractibleTermIso_inv_comp_contractibleIso_hom_f HB HA _ k hk

/-- Normal-form action of `(contractibleIso HA HB φ).hom.f k` on the outgoing section. -/
@[reassoc (attr := simp)]
theorem image_ι_squareZero_comp_contractibleIso_hom_f {k l : ι} (hkl : c.Rel k l) :
    Limits.image.ι (A.d k l) ≫ (squareZero HA).hom l k ≫ (contractibleIso HA HB φ).hom.f k =
      (φ k l hkl).hom ≫ Limits.image.ι (B.d k l) ≫ (squareZero HB).hom l k := by
  obtain rfl := (c.next_eq' hkl).symm
  simpa only [inl_contractibleTermIso_inv_assoc, inl_contractibleTermIso_inv, assoc] using
    inl_contractibleTermIso_inv_comp_contractibleIso_hom_f HA HB φ k hkl

/-- Normal-form action of `(contractibleIso HA HB φ).hom.f k` on the incoming image inclusion. -/
@[reassoc (attr := simp)]
theorem image_ι_comp_contractibleIso_hom_f {m k : ι} (hmk : c.Rel m k) :
    Limits.image.ι (A.d m k) ≫ (contractibleIso HA HB φ).hom.f k =
      (φ m k hmk).hom ≫ Limits.image.ι (B.d m k) := by
  obtain rfl := (c.prev_eq' hmk).symm
  simpa only [inr_contractibleTermIso_inv_assoc, inr_contractibleTermIso_inv, assoc] using
    inr_contractibleTermIso_inv_comp_contractibleIso_hom_f HA HB φ k hmk

/-- Normal-form composition of `(contractibleIso HA HB φ).hom.f k` with `Limits.factorThruImage`. -/
@[reassoc (attr := simp)]
theorem contractibleIso_hom_f_comp_factorThruImage {k l : ι} (hkl : c.Rel k l) :
    (contractibleIso HA HB φ).hom.f k ≫ Limits.factorThruImage (B.d k l) =
      Limits.factorThruImage (A.d k l) ≫ (φ k l hkl).hom := by
  obtain rfl := (c.next_eq' hkl).symm
  dsimp only [contractibleIso, Hom.isoOfComponents_hom_f, contractibleComponentIso,
    Iso.trans_hom, Iso.symm_hom]
  rw [← contractibleTermIso_hom_fst HB k, assoc, assoc, Iso.inv_hom_id_assoc,
    biprod.mapIso_hom, biprod.map_fst, extendImageIso_eq φ hkl, contractibleTermIso_hom_fst_assoc]

/-- Normal-form composition of `(contractibleIso HA HB φ).hom.f k` with the incoming retraction. -/
@[reassoc (attr := simp)]
theorem contractibleIso_hom_f_comp_squareZero_factorThruImage {m k : ι} (hmk : c.Rel m k) :
    (contractibleIso HA HB φ).hom.f k ≫ (squareZero HB).hom k m ≫
        Limits.factorThruImage (B.d m k) =
      (squareZero HA).hom k m ≫ Limits.factorThruImage (A.d m k) ≫ (φ m k hmk).hom := by
  obtain rfl := (c.prev_eq' hmk).symm
  dsimp only [contractibleIso, Hom.isoOfComponents_hom_f, contractibleComponentIso,
    Iso.trans_hom, Iso.symm_hom]
  rw [← contractibleTermIso_hom_snd HB k, assoc, assoc, Iso.inv_hom_id_assoc,
    biprod.mapIso_hom, biprod.map_snd, extendImageIso_eq φ hmk, contractibleTermIso_hom_snd_assoc]

/-- Normal-form action of `(contractibleIso HA HB φ).inv.f k` on the outgoing section. -/
@[reassoc (attr := simp)]
theorem image_ι_squareZero_comp_contractibleIso_inv_f {k l : ι} (hkl : c.Rel k l) :
    Limits.image.ι (B.d k l) ≫ (squareZero HB).hom l k ≫ (contractibleIso HA HB φ).inv.f k =
      (φ k l hkl).inv ≫ Limits.image.ι (A.d k l) ≫ (squareZero HA).hom l k := by
  rw [contractibleIso_inv_def]; exact image_ι_squareZero_comp_contractibleIso_hom_f HB HA _ hkl

/-- Normal-form action of `(contractibleIso HA HB φ).inv.f k` on the incoming image inclusion. -/
@[reassoc (attr := simp)]
theorem image_ι_comp_contractibleIso_inv_f {m k : ι} (hmk : c.Rel m k) :
    Limits.image.ι (B.d m k) ≫ (contractibleIso HA HB φ).inv.f k =
      (φ m k hmk).inv ≫ Limits.image.ι (A.d m k) := by
  rw [contractibleIso_inv_def]; exact image_ι_comp_contractibleIso_hom_f HB HA _ hmk

/-- Normal-form composition of `(contractibleIso HA HB φ).inv.f k` with `Limits.factorThruImage`. -/
@[reassoc (attr := simp)]
theorem contractibleIso_inv_f_comp_factorThruImage {k l : ι} (hkl : c.Rel k l) :
    (contractibleIso HA HB φ).inv.f k ≫ Limits.factorThruImage (A.d k l) =
      Limits.factorThruImage (B.d k l) ≫ (φ k l hkl).inv := by
  rw [contractibleIso_inv_def]; exact contractibleIso_hom_f_comp_factorThruImage HB HA _ hkl

/-- Normal-form composition of `(contractibleIso HA HB φ).inv.f k` with the incoming retraction. -/
@[reassoc (attr := simp)]
theorem contractibleIso_inv_f_comp_squareZero_factorThruImage {m k : ι} (hmk : c.Rel m k) :
    (contractibleIso HA HB φ).inv.f k ≫ (squareZero HA).hom k m ≫
        Limits.factorThruImage (A.d m k) =
      (squareZero HB).hom k m ≫ Limits.factorThruImage (B.d m k) ≫ (φ m k hmk).inv := by
  rw [contractibleIso_inv_def]
  exact contractibleIso_hom_f_comp_squareZero_factorThruImage HB HA _ hmk

/-- On related degrees $c.\mathrm{Rel}\ k\ l$, `(contractibleIso HA HB φ).hom.f k ≫ B.d k l`
simplifies to the composite through `(φ k l hkl).hom`. -/
@[reassoc]
theorem contractibleIso_hom_f_comp_d (k l : ι) (hkl : c.Rel k l) :
    (contractibleIso HA HB φ).hom.f k ≫ B.d k l =
      Limits.factorThruImage (A.d k l) ≫ (φ k l hkl).hom ≫ Limits.image.ι (B.d k l) := by
  simpa only [contractibleIso, Hom.isoOfComponents_hom_f] using
    contractibleComponentIso_hom_comp_d HA HB φ k l hkl

/-- On related degrees $c.\mathrm{Rel}\ k\ l$, `A.d k l ≫ (contractibleIso HA HB φ).hom.f l`
simplifies to the composite through `(φ k l hkl).hom`. -/
@[reassoc]
theorem d_comp_contractibleIso_hom_f (k l : ι) (hkl : c.Rel k l) :
    A.d k l ≫ (contractibleIso HA HB φ).hom.f l =
      Limits.factorThruImage (A.d k l) ≫ (φ k l hkl).hom ≫ Limits.image.ι (B.d k l) := by
  simpa only [contractibleIso, Hom.isoOfComponents_hom_f] using
    d_comp_contractibleComponentIso_hom HA HB φ k l hkl

/-- On related degrees $c.\mathrm{Rel}\ k\ l$, `(contractibleIso HA HB φ).inv.f k ≫ A.d k l`
simplifies to the composite through `(φ k l hkl).inv`. -/
@[reassoc]
theorem contractibleIso_inv_f_comp_d (k l : ι) (hkl : c.Rel k l) :
    (contractibleIso HA HB φ).inv.f k ≫ A.d k l =
      Limits.factorThruImage (B.d k l) ≫ (φ k l hkl).inv ≫ Limits.image.ι (A.d k l) := by
  rw [contractibleIso_inv_def]; exact contractibleIso_hom_f_comp_d HB HA _ k l hkl

/-- On related degrees $c.\mathrm{Rel}\ k\ l$, `B.d k l ≫ (contractibleIso HA HB φ).inv.f l`
simplifies to the composite through `(φ k l hkl).inv`. -/
@[reassoc]
theorem d_comp_contractibleIso_inv_f (k l : ι) (hkl : c.Rel k l) :
    B.d k l ≫ (contractibleIso HA HB φ).inv.f l =
      Limits.factorThruImage (B.d k l) ≫ (φ k l hkl).inv ≫ Limits.image.ι (A.d k l) := by
  rw [contractibleIso_inv_def]; exact d_comp_contractibleIso_hom_f HB HA _ k l hkl

/-- `PaperLib.HomologicalComplex.contractibleIso` induces the prescribed isomorphism
$\varphi_{k,l}$ on the differential image $\mathrm{im}(d_{k,l})$ whenever $c.\mathrm{Rel}\ k\ l$. -/
@[simp]
theorem isoImageDOfIso_contractibleIso (k l : ι) (hkl : c.Rel k l) :
    isoImageDOfIso (contractibleIso HA HB φ) k l = φ k l hkl := by
  ext
  rw [← cancel_mono (Limits.image.ι (B.d k l))]
  simp only [assoc, isoImageDOfIso_hom_comp_ι, Limits.image.fac_assoc,
    d_comp_contractibleIso_hom_f HA HB φ k l hkl]

end ContractibleIso

/-- Classification of contractible complexes up to isomorphism in an abelian category: two
contractible complexes $A$ and $B$ are isomorphic if and only if for every relation
$c.\mathrm{Rel}\ i\ j$ of the complex shape, the images of $A.d_{i,j}$ and $B.d_{i,j}$ are
isomorphic. -/
theorem nonempty_iso_of_contractible_iff {A B : _root_.HomologicalComplex C c}
    (HA : _root_.Homotopy (𝟙 A) 0) (HB : _root_.Homotopy (𝟙 B) 0) :
    Nonempty (A ≅ B) ↔
      ∀ i j : ι, c.Rel i j → Nonempty (Limits.image (A.d i j) ≅ Limits.image (B.d i j)) := by
  constructor
  · rintro ⟨e⟩ i j _
    exact ⟨isoImageDOfIso e i j⟩
  · intro h
    exact ⟨contractibleIso HA HB fun i j hij ↦ Classical.choice (h i j hij)⟩

end Abelian

section Witnesses

private noncomputable def doubleHomotopyIdZero {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] {X₀ X₁ : C} (f : X₀ ⟶ X₁) [IsIso f] {ι : Type*} {c : ComplexShape ι}
    {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (hne : i₀ ≠ i₁) :
    _root_.Homotopy (𝟙 (double f hi₀₁)) 0 := by
  classical
  let s : ∀ a b : ι, (double f hi₀₁).X a ⟶ (double f hi₀₁).X b := fun a b ↦
    if ha : a = i₁ then
      if hb : b = i₀ then
        eqToHom (by rw [ha]) ≫ (doubleXIso₁ f hi₀₁ hne).hom ≫ inv f ≫
          (doubleXIso₀ f hi₀₁).inv ≫ eqToHom (by rw [hb])
      else 0
    else 0
  have hs_self : s i₁ i₀ = (doubleXIso₁ f hi₀₁ hne).hom ≫ inv f ≫ (doubleXIso₀ f hi₀₁).inv := by
    dsimp only [s]
    rw [dite_eq_left rfl, dite_eq_left rfl]
    simp only [eqToHom_refl, id_comp, comp_id]
  have hs_ne : ∀ b : ι, s i₀ b = 0 := fun b ↦ by
    dsimp only [s]
    exact dite_eq_right hne
  refine
    { hom := s
      zero := fun a b hab ↦ ?_
      comm := fun k ↦ ?_ }
  · dsimp only [s]
    split_ifs with ha hb
    · subst ha hb
      exact (hab hi₀₁).elim
    · rfl
    · rfl
  · by_cases hk₀ : k = i₀
    · subst hk₀
      rw [id_f, zero_f, add_zero, dNext_eq s hi₀₁, prevD, AddMonoidHom.mk'_apply,
        hs_ne, zero_comp, add_zero, hs_self]
      simp [double_d f hi₀₁ hne]
    · by_cases hk₁ : k = i₁
      · subst hk₁
        rw [id_f, zero_f, add_zero, dNext, AddMonoidHom.mk'_apply, prevD_eq s hi₀₁,
          double_d_eq_zero₀ f hi₀₁ _ _ hne.symm, zero_comp, zero_add, hs_self]
        simp [double_d f hi₀₁ hne]
      · exact (isZero_double_X f hi₀₁ k hk₀ hk₁).eq_of_src _ _

-- Synthesized by typeclass resolution in `homotopyDoubleNegIdZeroInt`,
-- `contractibleDoubleIdIsoNegIdInt`, `contractibleDoubleIdIsoNegIdInt_def`, and
-- `contractibleDoubleIdIsoNegIdInt_hom_f_one`.
private instance isIso_neg_id_moduleCat_int : IsIso (-𝟙 (ModuleCat.of ℤ ℤ)) :=
  ⟨⟨-𝟙 (ModuleCat.of ℤ ℤ), by simp, by simp⟩⟩

/-- Contracting null-homotopy on the two-term chain complex
$\mathrm{double}(\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ in
$\mathrm{ChainComplex}(\mathrm{Mod}_{\mathbb{Z}}, \mathbb{N})$. -/
noncomputable def homotopyDoubleIdZeroInt :
    _root_.Homotopy (𝟙 (double (𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0))) 0 :=
  doubleHomotopyIdZero (𝟙 (ModuleCat.of ℤ ℤ)) (by simp) (by decide)

/-- Contracting null-homotopy on the two-term chain complex
$\mathrm{double}(-\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ in
$\mathrm{ChainComplex}(\mathrm{Mod}_{\mathbb{Z}}, \mathbb{N})$. -/
noncomputable def homotopyDoubleNegIdZeroInt :
    _root_.Homotopy (𝟙 (double (-𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0))) 0 :=
  doubleHomotopyIdZero (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp) (by decide)

/-- Contracting null-homotopy on the zero chain complex
$0 : \mathrm{ChainComplex}(\mathrm{Mod}_{\mathbb{Z}}, \mathbb{N})$. -/
noncomputable def homotopyZeroComplexInt :
    _root_.Homotopy (𝟙 (0 : ChainComplex (ModuleCat ℤ) ℕ)) 0 :=
  _root_.Homotopy.ofEq ((Limits.isZero_zero _).eq_of_src _ _)

/-- The differential image in bidegree $(1, 0)$ of
$\mathrm{double}(\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ is non-zero. -/
theorem not_isZero_image_double_id_int_d :
    ¬ IsZero (Limits.image
      ((double (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0)).d 1 0)) := by
  let D := double (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0)
  have hd : D.d 1 0 =
      (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp)).hom ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        (doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp) (by decide)).inv :=
    double_d _ _ (by decide)
  have : Mono (D.d 1 0) := by
    rw [hd]
    infer_instance
  let e : Limits.image (D.d 1 0) ≅ ModuleCat.of ℤ ℤ :=
    Limits.imageMonoIsoSource (D.d 1 0) ≪≫
      doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp)
  exact fun hZero ↦
    not_subsingleton ℤ (ModuleCat.isZero_of_iff_subsingleton.1 (hZero.of_iso e.symm))

/-- The two contractible chain complexes $\mathrm{double}(\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ and
$\mathrm{double}(-\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ over $\mathbb{Z}$ are distinct complexes
(their bidegree-$(1, 0)$ differentials differ by a sign on $\mathbb{Z}$). -/
theorem double_id_ne_double_neg_id_int :
    double (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0) ≠
      double (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0) := by
  have h10 : (ComplexShape.down ℕ).Rel 1 0 := by simp
  intro hEq
  have hcomm := (eqToHom hEq).comm 1 0
  have h₀ : (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h10).inv ≫ (eqToHom hEq).f 1 ≫
      (doubleXIso₀ (-𝟙 (ModuleCat.of ℤ ℤ)) h10).hom = 𝟙 (ModuleCat.of ℤ ℤ) := by
    have p₁ : (double (𝟙 (ModuleCat.of ℤ ℤ)) h10).X 1 = ModuleCat.of ℤ ℤ := dite_eq_left rfl
    have p₂ : (double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).X 1 = ModuleCat.of ℤ ℤ := dite_eq_left rfl
    rw [eqToHom_f]
    change eqToHom p₁.symm ≫ eqToHom congr(($hEq).X 1) ≫ eqToHom p₂ = 𝟙 (ModuleCat.of ℤ ℤ)
    simp
  have h₁ : (doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) h10 (by decide)).inv ≫ (eqToHom hEq).f 0 ≫
      (doubleXIso₁ (-𝟙 (ModuleCat.of ℤ ℤ)) h10 (by decide)).hom = 𝟙 (ModuleCat.of ℤ ℤ) := by
    dsimp [doubleXIso₁, eqToIso]
    simp
  have hid : -𝟙 (ModuleCat.of ℤ ℤ) = 𝟙 (ModuleCat.of ℤ ℤ) := calc
    -𝟙 (ModuleCat.of ℤ ℤ)
        = ((doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h10).inv ≫ (eqToHom hEq).f 1 ≫
            (doubleXIso₀ (-𝟙 (ModuleCat.of ℤ ℤ)) h10).hom) ≫ (-𝟙 (ModuleCat.of ℤ ℤ)) := by
          rw [h₀, id_comp]
    _ = (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h10).inv ≫
          ((eqToHom hEq).f 1 ≫ (double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0) ≫
          (doubleXIso₁ (-𝟙 (ModuleCat.of ℤ ℤ)) h10 (by decide)).hom := by
          simp [double_d _ h10 (by decide)]
    _ = (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h10).inv ≫
          ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0 ≫ (eqToHom hEq).f 0) ≫
          (doubleXIso₁ (-𝟙 (ModuleCat.of ℤ ℤ)) h10 (by decide)).hom := by
          rw [hcomm]
    _ = (doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) h10 (by decide)).inv ≫ (eqToHom hEq).f 0 ≫
          (doubleXIso₁ (-𝟙 (ModuleCat.of ℤ ℤ)) h10 (by decide)).hom := by
          simp [double_d _ h10 (by decide)]
    _ = 𝟙 (ModuleCat.of ℤ ℤ) := h₁
  have h1 : (-1 : ℤ) = 1 := congr(($hid).hom (1 : ℤ))
  omega

/-- Explicit isomorphism between the two distinct nontrivial contractible chain complexes
$\mathrm{double}(\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ and
$\mathrm{double}(-\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ over $\mathbb{Z}$, constructed via
`PaperLib.HomologicalComplex.contractibleIso`. -/
noncomputable def contractibleDoubleIdIsoNegIdInt :
    double (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0) ≅
      double (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0) := by
  have h10 : (ComplexShape.down ℕ).Rel 1 0 := by simp
  refine contractibleIso homotopyDoubleIdZeroInt homotopyDoubleNegIdZeroInt fun i j hij ↦ ?_
  by_cases hj : j = 0
  · subst hj
    have hi : i = 1 := by simpa [ComplexShape.down_Rel] using hij.symm
    subst hi
    have : Mono ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0) := by
      rw [double_d _ _ (by decide)]
      infer_instance
    have : Mono ((double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0) := by
      rw [double_d _ _ (by decide)]
      infer_instance
    exact Limits.imageMonoIsoSource ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0) ≪≫
      doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h10 ≪≫
      (doubleXIso₀ (-𝟙 (ModuleCat.of ℤ ℤ)) h10).symm ≪≫
      (Limits.imageMonoIsoSource ((double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0)).symm
  · have hi : i ≠ 1 := by
      have hrel : j + 1 = i := hij
      omega
    exact Limits.imageZero' (double_d_eq_zero₀ _ _ i j hi) ≪≫
      (Limits.imageZero' (double_d_eq_zero₀ _ _ i j hi)).symm

/-- Definitional formula for `PaperLib.HomologicalComplex.contractibleDoubleIdIsoNegIdInt` via
`PaperLib.HomologicalComplex.contractibleIso`. -/
theorem contractibleDoubleIdIsoNegIdInt_def :
    contractibleDoubleIdIsoNegIdInt =
      let h10 : (ComplexShape.down ℕ).Rel 1 0 := by simp
      contractibleIso homotopyDoubleIdZeroInt homotopyDoubleNegIdZeroInt fun i j hij ↦
        if hj : j = 0 then
          have hi : i = 1 := by simpa [ComplexShape.down_Rel, hj] using hij.symm
          have : Mono ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d i j) := by
            subst hi hj; rw [double_d _ _ (by decide)]; infer_instance
          have : Mono ((double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).d i j) := by
            subst hi hj; rw [double_d _ _ (by decide)]; infer_instance
          Limits.imageMonoIsoSource ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d i j) ≪≫
            eqToIso (congrArg (double (𝟙 (ModuleCat.of ℤ ℤ)) h10).X hi) ≪≫
            doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h10 ≪≫
            (doubleXIso₀ (-𝟙 (ModuleCat.of ℤ ℤ)) h10).symm ≪≫
            eqToIso (congrArg (double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).X hi.symm) ≪≫
            (Limits.imageMonoIsoSource ((double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).d i j)).symm
        else
          have hi : i ≠ 1 := by have : j + 1 = i := hij; omega
          Limits.imageZero' (double_d_eq_zero₀ _ _ i j hi) ≪≫
            (Limits.imageZero' (double_d_eq_zero₀ _ _ i j hi)).symm := by
  dsimp only [contractibleDoubleIdIsoNegIdInt]
  congr 1; funext i j hij; split_ifs with hj
  · subst hj
    have hi : i = 1 := by simpa [ComplexShape.down_Rel] using hij.symm
    subst hi; simp
  · rfl

/-- Degree-`1` forward component of `contractibleDoubleIdIsoNegIdInt`. -/
@[simp]
theorem contractibleDoubleIdIsoNegIdInt_hom_f_one :
    contractibleDoubleIdIsoNegIdInt.hom.f 1 =
      (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp)).hom ≫
        (doubleXIso₀ (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp)).inv := by
  have h10 : (ComplexShape.down ℕ).Rel 1 0 := by simp
  have : Mono ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0) := by
    rw [double_d _ _ (by decide)]; infer_instance
  have : Mono ((double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0) := by
    rw [double_d _ _ (by decide)]; infer_instance
  have hfac : Limits.factorThruImage ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0) ≫
      (Limits.imageMonoIsoSource ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0)).hom = 𝟙 _ := by
    rw [← cancel_mono ((double (𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0)]; simp
  rw [← cancel_mono ((double (-𝟙 (ModuleCat.of ℤ ℤ)) h10).d 1 0),
    contractibleDoubleIdIsoNegIdInt_def, contractibleIso_hom_f_comp_d _ _ _ 1 0 h10]
  simp [reassoc_of% hfac]

/-- Degree-`0` forward component of `contractibleDoubleIdIsoNegIdInt`. -/
@[simp]
theorem contractibleDoubleIdIsoNegIdInt_hom_f_zero :
    contractibleDoubleIdIsoNegIdInt.hom.f 0 =
      -((doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp) (by decide)).hom ≫
        (doubleXIso₁ (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp) (by decide)).inv) := by
  have h10 : (ComplexShape.down ℕ).Rel 1 0 := by simp
  have hcomm := contractibleDoubleIdIsoNegIdInt.hom.comm 1 0
  rw [contractibleDoubleIdIsoNegIdInt_hom_f_one, double_d _ h10 (by decide),
    double_d _ h10 (by decide)] at hcomm
  simp only [assoc, Iso.inv_hom_id_assoc, id_comp, Preadditive.neg_comp] at hcomm
  rw [← cancel_epi ((doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h10).hom ≫
    (doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) h10 (by decide)).inv)]
  simpa only [assoc, Preadditive.comp_neg, Iso.inv_hom_id_assoc] using hcomm.symm

/-- Outside degrees `0` and `1`, `contractibleDoubleIdIsoNegIdInt.hom.f n` vanishes. -/
theorem contractibleDoubleIdIsoNegIdInt_hom_f_eq_zero (n : ℕ) (hn₀ : n ≠ 0) (hn₁ : n ≠ 1) :
    contractibleDoubleIdIsoNegIdInt.hom.f n = 0 :=
  (isZero_double_X (𝟙 (ModuleCat.of ℤ ℤ)) (by simp) n hn₁ hn₀).eq_of_src _ _

/-- Degree-`1` inverse component of `contractibleDoubleIdIsoNegIdInt`. -/
@[simp]
theorem contractibleDoubleIdIsoNegIdInt_inv_f_one :
    contractibleDoubleIdIsoNegIdInt.inv.f 1 =
      (doubleXIso₀ (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp)).hom ≫
        (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp)).inv := by
  have hid : contractibleDoubleIdIsoNegIdInt.hom.f 1 ≫
      contractibleDoubleIdIsoNegIdInt.inv.f 1 = 𝟙 _ := by
    simpa only [comp_f, id_f] using congr_hom contractibleDoubleIdIsoNegIdInt.hom_inv_id 1
  rw [← cancel_epi (contractibleDoubleIdIsoNegIdInt.hom.f 1), hid]
  simp

/-- Degree-`0` inverse component of `contractibleDoubleIdIsoNegIdInt`. -/
@[simp]
theorem contractibleDoubleIdIsoNegIdInt_inv_f_zero :
    contractibleDoubleIdIsoNegIdInt.inv.f 0 =
      -((doubleXIso₁ (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp) (by decide)).hom ≫
        (doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp) (by decide)).inv) := by
  have hid : contractibleDoubleIdIsoNegIdInt.hom.f 0 ≫
      contractibleDoubleIdIsoNegIdInt.inv.f 0 = 𝟙 _ := by
    simpa only [comp_f, id_f] using congr_hom contractibleDoubleIdIsoNegIdInt.hom_inv_id 0
  rw [← cancel_epi (contractibleDoubleIdIsoNegIdInt.hom.f 0), hid]
  simp

/-- Outside degrees `0` and `1`, `contractibleDoubleIdIsoNegIdInt.inv.f n` vanishes. -/
theorem contractibleDoubleIdIsoNegIdInt_inv_f_eq_zero (n : ℕ) (hn₀ : n ≠ 0) (hn₁ : n ≠ 1) :
    contractibleDoubleIdIsoNegIdInt.inv.f n = 0 :=
  (isZero_double_X (-𝟙 (ModuleCat.of ℤ ℤ)) (by simp) n hn₁ hn₀).eq_of_src _ _

/-- The contractible chain complexes $\mathrm{double}(\mathrm{id}_{\mathbb{Z}}, 1 \to 0)$ and
$0 : \mathrm{ChainComplex}(\mathrm{Mod}_{\mathbb{Z}}, \mathbb{N})$ are not isomorphic, because
their differential images in bidegree $(1, 0)$ are $\mathbb{Z}$ and $0$. -/
theorem not_nonempty_double_id_int_iso_zero :
    ¬ Nonempty (double (𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0) ≅
      (0 : ChainComplex (ModuleCat ℤ) ℕ)) := by
  rw [nonempty_iso_of_contractible_iff homotopyDoubleIdZeroInt homotopyZeroComplexInt]
  intro h
  obtain ⟨e⟩ := h 1 0 (by simp)
  have hd0 : ((0 : ChainComplex (ModuleCat ℤ) ℕ).d 1 0) = 0 :=
    ((eval (ModuleCat ℤ) (ComplexShape.down ℕ) 1).map_isZero
      (Limits.isZero_zero _)).eq_of_src _ _
  have hZero₀ : IsZero (Limits.image ((0 : ChainComplex (ModuleCat ℤ) ℕ).d 1 0)) :=
    (Limits.isZero_zero (ModuleCat ℤ)).of_iso (Limits.imageZero' hd0)
  exact not_isZero_image_double_id_int_d (hZero₀.of_iso e)

end Witnesses

end HomologicalComplex

end PaperLib
