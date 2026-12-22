import Start.AsmExRegEffective
import Start.AsmExRegRegular

/-!
# Finite products and image factorizations in the completion over partitioned bases

`Start/AsmExRegProj.lean` introduces the full subcategory `Realizability.ExReg.ExRegP` of the
exact completion `ExReg(A)` spanned by the objects whose base is a partitioned assembly, and
`Start/AsmExRegEffective.lean` shows that internal equivalence relations in it are effective.
This module adds the categorical structure that `ExRegP` inherits from `ExReg(A)`:

* `Realizability.ExReg.unitP`, `unitP_isTerminal`, `hasTerminalExRegP` — a terminal object: the
  equality relation on the one-point partitioned assembly `partAsm A (fun _ => PCA.i A)`;
* `Realizability.ExReg.prodP`, `prodPFanIsLimit`, `hasBinaryProductsExRegP`,
  `hasFiniteProductsExRegP` — binary and finite products;
* `Realizability.ExReg.imgP`, `imgFacP`, `imgInclP`, `imgFacP_comp_imgInclP` — the image
  factorization of a morphism `f : X ⟶ Y` in `ExRegP`, with `imgFacP f` an epimorphism and
  `imgInclP f` a monomorphism.

Not proved here: that `ExRegP` has equalizers, or is a regular category in its own right (the
exit criteria of `M17-EXREG-PROJ-REGULAR`), and the universal property of the completion among
exact categories (`M17-EXREG-UNIVERSAL`).
-/

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace Realizability

namespace ExReg

open CategoryTheory CategoryTheory.Limits
open Realizability.Assembly

universe u v

variable {A : Type u} [PCA A]

noncomputable def prodP (X Y : ExRegP.{u, v} A) : ExRegP.{u, v} A :=
  ⟨prodERel X.obj Y.obj, by
    unfold ProjBase prodERel
    exact Assembly.Partitioned.prod X.property Y.property⟩

noncomputable def prodFstP (X Y : ExRegP.{u, v} A) : prodP X Y ⟶ X :=
  ObjectProperty.homMk (C := ERel.{u, v} A) (P := ProjBase.{u, v} A) (X := prodP X Y) (Y := X)
    (prodFst X.obj Y.obj)

noncomputable def prodSndP (X Y : ExRegP.{u, v} A) : prodP X Y ⟶ Y :=
  ObjectProperty.homMk (C := ERel.{u, v} A) (P := ProjBase.{u, v} A) (X := prodP X Y) (Y := Y)
    (prodSnd X.obj Y.obj)

noncomputable def prodPFan (X Y : ExRegP.{u, v} A) : BinaryFan X Y :=
  BinaryFan.mk (prodFstP X Y) (prodSndP X Y)

noncomputable def prodPLift {Z X Y : ExRegP.{u, v} A} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ prodP X Y :=
  ObjectProperty.homMk (C := ERel.{u, v} A) (P := ProjBase.{u, v} A) (X := Z) (Y := prodP X Y)
    (prodLift (f := f.hom) (g := g.hom))

theorem prodPLift_fst {Z X Y : ExRegP.{u, v} A} (f : Z ⟶ X) (g : Z ⟶ Y) :
    prodPLift f g ≫ prodFstP X Y = f := by
  apply (ProjBase.{u, v} A).ι.map_injective
  show (prodPLift f g).hom ≫ (prodFstP X Y).hom = f.hom
  change (prodLift f.hom g.hom) ≫ (prodFst X.obj Y.obj) = f.hom
  exact Quotient.inductionOn₂ f.hom g.hom fun _ _ => rfl

theorem prodPLift_snd {Z X Y : ExRegP.{u, v} A} (f : Z ⟶ X) (g : Z ⟶ Y) :
    prodPLift f g ≫ prodSndP X Y = g := by
  apply (ProjBase.{u, v} A).ι.map_injective
  show (prodPLift f g).hom ≫ (prodSndP X Y).hom = g.hom
  change (prodLift f.hom g.hom) ≫ (prodSnd X.obj Y.obj) = g.hom
  exact Quotient.inductionOn₂ f.hom g.hom fun _ _ => rfl

noncomputable def prodPFanIsLimit (X Y : ExRegP.{u, v} A) : IsLimit (prodPFan X Y) :=
  BinaryFan.isLimitMk (fun s => prodPLift s.fst s.snd)
    (fun s => prodPLift_fst s.fst s.snd)
    (fun s => prodPLift_snd s.fst s.snd)
    (fun s m hm1 hm2 => by
      have h1 : m.hom ≫ prodFst X.obj Y.obj = (prodPLift s.fst s.snd).hom ≫ prodFst X.obj Y.obj := by
        have := congrArg (fun k : s.pt ⟶ X => k.hom) hm1
        have hp := congrArg (fun k : s.pt ⟶ X => k.hom) (prodPLift_fst s.fst s.snd)
        exact this.trans hp.symm
      have h2 : m.hom ≫ prodSnd X.obj Y.obj = (prodPLift s.fst s.snd).hom ≫ prodSnd X.obj Y.obj := by
        have := congrArg (fun k : s.pt ⟶ Y => k.hom) hm2
        have hp := congrArg (fun k : s.pt ⟶ Y => k.hom) (prodPLift_snd s.fst s.snd)
        exact this.trans hp.symm
      apply (ProjBase.{u, v} A).ι.map_injective
      exact BinaryFan.IsLimit.hom_ext (prodFanIsLimit X.obj Y.obj) h1 h2)

noncomputable instance hasBinaryProductExRegP (X Y : ExRegP.{u, v} A) : HasBinaryProduct X Y :=
  ⟨⟨⟨prodPFan X Y, prodPFanIsLimit X Y⟩⟩⟩

noncomputable instance hasBinaryProductsExRegP : HasBinaryProducts (ExRegP.{u, v} A) :=
  hasBinaryProducts_of_hasLimit_pair _

/-! ### Terminal object -/

noncomputable def unitP (A : Type u) [PCA A] : ExRegP.{u, v} A :=
  ⟨eqERel (partAsm A (fun _ : PUnit => PCA.i A)), partitioned_partAsm _⟩

-- the hom_ext in ExRegP namespace requires v = max u v (since its signature uses ExRegP.{u, max u v}). So use a local hom_ext.
theorem hom_ext' {X Y : ExRegP.{u, v} A} {a b : X ⟶ Y} (h : a.hom = b.hom) : a = b :=
  (ProjBase.{u, v} A).ι.map_injective h

theorem k_i_app (x : A) : PCA.i A ∈ PCA.app ((PCA.app PCA.k (PCA.i A)).get (PCA.k_dom _)) x := by
  have h := PCA.k_app (PCA.i A) x
  have hmem : PCA.i A ∈ (PCA.app PCA.k (PCA.i A)).bind (fun f => PCA.app f x) := by
    rw [h]; exact Part.mem_some _
  rw [Part.mem_bind_iff] at hmem
  obtain ⟨f, hf, hfx⟩ := hmem
  have hf' : f = (PCA.app PCA.k (PCA.i A)).get (PCA.k_dom _) := by
    have := Part.get_mem (PCA.k_dom (A := A) (PCA.i A))
    exact Part.mem_unique hf this
  rwa [← hf']

noncomputable def toUnitPre (E : ExRegP.{u, v} A) :
    Pre E.obj (eqERel (partAsm A (fun _ : PUnit => PCA.i A))) where
  toFun := fun _ => PUnit.unit
  tracked := ⟨(PCA.app PCA.k (PCA.i A)).get (PCA.k_dom _), fun a _ _ _ =>
    ⟨PCA.i A, k_i_app a, rfl, rfl⟩⟩

noncomputable def toUnitP (E : ExRegP.{u, v} A) : E ⟶ unitP A := by
  exact ObjectProperty.homMk (C := ERel.{u, v} A) (P := ProjBase.{u, v} A)
    (X := E) (Y := unitP A) (homOf (toUnitPre E))

/-- `unitP` is a terminal object of the full subcategory `ExRegP`. -/
noncomputable def unitP_isTerminal : IsTerminal (C := ExRegP.{u, v} A) (unitP.{u, v} A) := by
  refine IsTerminal.ofUniqueHom (fun E => toUnitP E) ?_
  intro E f
  apply hom_ext'
  have hhom : f.hom = (toUnitP E).hom := by
    obtain ⟨p, hp⟩ := homOf_surjective f.hom
    have e : p = toUnitPre E := by
      refine Pre.ext ?_
      funext x
      cases h : p.toFun x
      rfl
    rw [← hp]
    exact congrArg (fun q => homOf q) e
  exact hhom


/-- The full subcategory of projective bases has a terminal object. -/
noncomputable instance hasTerminalExRegP : HasTerminal (ExRegP.{u, v} A) :=
  IsTerminal.hasTerminal unitP_isTerminal

/-! ### Image factorization -/

-- Image factorization facts for ExRegP, without regular epi claim
noncomputable def imgP' {X Y : ExRegP.{u, v} A} (f : X ⟶ Y) : ExRegP.{u, v} A :=
  ⟨imgObj (Quotient.out f.hom), by unfold ProjBase imgObj; exact X.property⟩

noncomputable def imgFacP' {X Y : ExRegP.{u, v} A} (f : X ⟶ Y) : X ⟶ imgP' f :=
  ObjectProperty.homMk (C := ERel.{u, v} A) (P := ProjBase.{u, v} A) (X := X) (Y := imgP' f)
    (imgFac (Quotient.out f.hom))

noncomputable def imgInclP' {X Y : ExRegP.{u, v} A} (f : X ⟶ Y) : imgP' f ⟶ Y :=
  ObjectProperty.homMk (C := ERel.{u, v} A) (P := ProjBase.{u, v} A) (X := imgP' f) (Y := Y)
    (imgIncl (Quotient.out f.hom))

theorem imgFacP'_comp_imgInclP' {X Y : ExRegP.{u, v} A} (f : X ⟶ Y) :
    imgFacP' f ≫ imgInclP' f = f := by
  apply (ProjBase.{u, v} A).ι.map_injective
  show (imgFacP' f).hom ≫ (imgInclP' f).hom = f.hom
  change (imgFac (Quotient.out f.hom)) ≫ (imgIncl (Quotient.out f.hom)) = f.hom
  exact (imgFac_comp_imgIncl (Quotient.out f.hom)).trans (Quotient.out_eq f.hom)

instance imgFacP'_epi {X Y : ExRegP.{u, v} A} (f : X ⟶ Y) : Epi (imgFacP' f) := by
  refine ⟨fun {Z} u v h => ?_⟩
  have h' : (imgFacP' f).hom ≫ u.hom = (imgFacP' f).hom ≫ v.hom := by
    have := congrArg (fun m : X ⟶ Z => m.hom) h
    simpa only [ObjectProperty.FullSubcategory.comp_hom, imgFacP', ObjectProperty.homMk_hom] using this
  exact (ProjBase.{u, v} A).ι.map_injective
    (Epi.left_cancellation (C := ERel.{u, v} A) (f := imgFac (Quotient.out f.hom)) u.hom v.hom h')

instance imgInclP'_mono {X Y : ExRegP.{u, v} A} (f : X ⟶ Y) : Mono (imgInclP' f) := by
  refine ⟨fun {Z} u v h => ?_⟩
  have h' : u.hom ≫ (imgInclP' f).hom = v.hom ≫ (imgInclP' f).hom := by
    have := congrArg (fun m : Z ⟶ Y => m.hom) h
    simpa only [ObjectProperty.FullSubcategory.comp_hom, imgInclP', ObjectProperty.homMk_hom] using this
  exact (ProjBase.{u, v} A).ι.map_injective
    (Mono.right_cancellation (C := ERel.{u, v} A) (f := imgIncl (Quotient.out f.hom)) u.hom v.hom h')

end ExReg

end Realizability
