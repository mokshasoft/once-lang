{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.Core.Values where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.IR.Semantics.Polynomial
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.IR.Semantics.Value
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Polynomial
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Val.coerce-base-to-full
d_coerce'45'base'45'to'45'full_10 ::
  Integer ->
  (MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
   MAlonzo.Code.Once.Spec.Type.T_Kind_70) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> AgdaAny -> AgdaAny
d_coerce'45'base'45'to'45'full_10 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'base'45'to'45'full_422
      v2 v3 v4
-- Val.coerce-full-to-base
d_coerce'45'full'45'to'45'base_12 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> AgdaAny -> AgdaAny
d_coerce'45'full'45'to'45'base_12 v0 v1 v2
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'full'45'to'45'base_386
      v1 v2
-- Val.coerce-functor
d_coerce'45'functor_14 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> AgdaAny -> AgdaAny
d_coerce'45'functor_14 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'functor_254 v1 v3
-- Val.coerce-functor⁻¹
d_coerce'45'functor'8315''185'_16 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> AgdaAny -> AgdaAny
d_coerce'45'functor'8315''185'_16 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'functor'8315''185'_298
      v1 v3
-- Val.coerce-μ-in
d_coerce'45'μ'45'in_18 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 -> () -> AgdaAny -> AgdaAny
d_coerce'45'μ'45'in_18 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'μ'45'in_456 v1 v3
-- Val.coerce-μ-out
d_coerce'45'μ'45'out_20 ::
  Integer ->
  (MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
   MAlonzo.Code.Once.Spec.Type.T_Kind_70) ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_WFFun_118 -> () -> AgdaAny -> AgdaAny
d_coerce'45'μ'45'out_20 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'μ'45'out_502 v2
      v3 v5
-- Val.coerce-ν-in
d_coerce'45'ν'45'in_22 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 -> () -> AgdaAny -> AgdaAny
d_coerce'45'ν'45'in_22 v0
  = coe MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'ν'45'in_618
-- Val.coerce-ν-out
d_coerce'45'ν'45'out_24 ::
  Integer ->
  (MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
   MAlonzo.Code.Once.Spec.Type.T_Kind_70) ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_WFFun_118 -> () -> AgdaAny -> AgdaAny
d_coerce'45'ν'45'out_24 v0 v1 v2
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_coerce'45'ν'45'out_628 v2
-- Val.eraseᵍ
d_erase'7501'_26 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> AgdaAny -> AgdaAny
d_erase'7501'_26 v0 v1 v2
  = coe MAlonzo.Code.Once.IR.Semantics.Value.du_erase'7501'_112 v1 v2
-- Val.sem-CoIn
d_sem'45'CoIn_28 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Polynomial.T_νS_18
d_sem'45'CoIn_28 v0 v1 v2
  = coe MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'CoIn_648 v1 v2
-- Val.sem-CoOut
d_sem'45'CoOut_30 ::
  Integer ->
  (MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
   MAlonzo.Code.Once.Spec.Type.T_Kind_70) ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_WFFun_118 ->
  MAlonzo.Code.Once.IR.Semantics.Polynomial.T_νS_18 ->
  MAlonzo.Code.Once.Res.T_Res_6
d_sem'45'CoOut_30 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'CoOut_636 v2 v3 v4
-- Val.sem-In
d_sem'45'In_32 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  AgdaAny -> MAlonzo.Code.Once.Spec.Polynomial.T_μS_82
d_sem'45'In_32 v0 v1 v2
  = coe MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'In_544 v1 v2
-- Val.sem-Out
d_sem'45'Out_34 ::
  Integer ->
  (MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
   MAlonzo.Code.Once.Spec.Type.T_Kind_70) ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_WFFun_118 ->
  MAlonzo.Code.Once.Spec.Polynomial.T_μS_82 -> AgdaAny
d_sem'45'Out_34 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'Out_556 v2 v3 v4
-- Val.sem-ana
d_sem'45'ana_36 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Polynomial.T_νS_18
d_sem'45'ana_36 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'ana_660 v0 v1 v3 v4
-- Val.sem-cata
d_sem'45'cata_38 ::
  Integer ->
  (MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
   MAlonzo.Code.Once.Spec.Type.T_Kind_70) ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_WFFun_118 ->
  () ->
  (AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Polynomial.T_μS_82 -> AgdaAny
d_sem'45'cata_38 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'cata_572 v2 v3 v5
-- Val.sem-fmap
d_sem'45'fmap_40 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  () -> () -> (AgdaAny -> AgdaAny) -> AgdaAny -> AgdaAny
d_sem'45'fmap_40 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'fmap_344 v1 v4 v5
-- Val.sem-para
d_sem'45'para_42 ::
  Integer ->
  (MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
   MAlonzo.Code.Once.Spec.Type.T_Kind_70) ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Type.T_WFFun_118 ->
  () ->
  (AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Polynomial.T_μS_82 -> AgdaAny
d_sem'45'para_42 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_sem'45'para_592 v2 v3 v5 v6
-- Val.semAnaLayer
d_semAnaLayer_44 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.Res.T_Res_6 -> MAlonzo.Code.Once.Res.T_Res_6
d_semAnaLayer_44 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_semAnaLayer_668 v0 v1 v3 v4
-- Val.sfmapSemAna
d_sfmapSemAna_46 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Fun_12 ->
  MAlonzo.Code.Once.Spec.Polynomial.T_SFunctor_6 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) -> AgdaAny -> AgdaAny
d_sfmapSemAna_46 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.IR.Semantics.Value.du_sfmapSemAna_678 v0 v1 v2 v4
      v5
-- Val.⟦_⟧
d_'10214'_'10215'_48 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> ()
d_'10214'_'10215'_48 = erased
-- Val.⟦_⟧F
d_'10214'_'10215'F_50 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Fun_12 -> () -> ()
d_'10214'_'10215'F_50 = erased
-- Val.⟦_⟧ᵍ
d_'10214'_'10215''7501'_52 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> ()
d_'10214'_'10215''7501'_52 = erased
-- Val.⟦μ⟧
d_'10214'μ'10215'_54 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Fun_12 -> ()
d_'10214'μ'10215'_54 = erased
-- Val.⟦ν⟧
d_'10214'ν'10215'_56 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Fun_12 -> ()
d_'10214'ν'10215'_56 = erased
-- Once.LinCore.Core.Values._.Coalg
d_Coalg_90 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_Coalg_90 ~v0 ~v1 = du_Coalg_90
du_Coalg_90 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_Coalg_90
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614
-- Once.LinCore.Core.Values._.Defs
d_Defs_96 a0 a1 a2 = ()
-- Once.LinCore.Core.Values._.Gd
d_Gd_104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_104 = erased
-- Once.LinCore.Core.Values._.Gr
d_Gr_106 a0 a1 = ()
-- Once.LinCore.Core.Values._.Kd
d_Kd_114 a0 a1 = ()
-- Once.LinCore.Core.Values._.LF
d_LF_122 a0 a1 = ()
-- Once.LinCore.Core.Values._.LF∙
d_LF'8729'_124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_124 ~v0 ~v1 = du_LF'8729'_124
du_LF'8729'_124 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_124
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Core.Values._.LTy
d_LTy_128 a0 a1 = ()
-- Once.LinCore.Core.Values._.Tm
d_Tm_158 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Core.Values._.⌜_⌝
d_'8988'_'8989'_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_494 ~v0 ~v1 = du_'8988'_'8989'_494
du_'8988'_'8989'_494 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_494
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.Core.Values._.⟦_⟧f
d_'10214'_'10215'f_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 -> ()
d_'10214'_'10215'f_498 = erased
-- Once.LinCore.Core.Values.wsz
d_wsz_816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_816 ~v0 ~v1 v2 = du_wsz_816 v2
du_wsz_816 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_816 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe addInt (coe du_wsz_816 (coe v1)) (coe du_wsz_816 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v1 v2
        -> coe
             addInt (coe (1 :: Integer))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe du_wsz_816 (coe v1))
                (coe du_wsz_816 (coe v2)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v1 v2
        -> coe du_wsz_816 (coe v2)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v1 v2 v3 v4
        -> coe (1 :: Integer)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v1
        -> coe (1 :: Integer)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v1
        -> coe (1 :: Integer)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe (1 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.hdr
d_hdr_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer
d_hdr_844 ~v0 ~v1 = du_hdr_844
du_hdr_844 :: Integer
du_hdr_844 = coe (5 :: Integer)
-- Once.LinCore.Core.Values.szμ
d_szμ_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
d_szμ_846 ~v0 ~v1 v2 = du_szμ_846 v2
du_szμ_846 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_szμ_846 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
      (coe
         du_wsz_816
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v0))))
-- Once.LinCore.Core.Values.szc
d_szc_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_szc_850 ~v0 ~v1 v2 = du_szc_850 v2
du_szc_850 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_szc_850 v0
  = coe addInt (coe du_hdr_844) (coe du_wsz_816 (coe v0))
-- Once.LinCore.Core.Values.szν
d_szν_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_szν_854 ~v0 ~v1 v2 v3 = du_szν_854 v2 v3
du_szν_854 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_szν_854 v0 v1
  = coe
      addInt (coe du_hdr_844)
      (coe
         du_wsz_816
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614 (coe v0)
               (coe v1))
            (coe v1)))
-- Once.LinCore.Core.Values.Id
d_Id_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Id_860 = erased
-- Once.LinCore.Core.Values.serial
d_serial_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_serial_862 ~v0 ~v1 v2 = du_serial_862 v2
du_serial_862 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_serial_862 v0
  = coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)
-- Once.LinCore.Core.Values.≟ᵢ-k
d_'8799''7522''45'k_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_'8799''7522''45'k_870 ~v0 ~v1 ~v2 ~v3 ~v4 v5
  = du_'8799''7522''45'k_870 v5
du_'8799''7522''45'k_870 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_'8799''7522''45'k_870 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe
                    seq (coe v2)
                    (coe
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                       (coe v1)
                       (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased))
             else coe
                    seq (coe v2)
                    (coe
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                       (coe v1)
                       (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.≟ᵢ-n
d_'8799''7522''45'n_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_'8799''7522''45'n_884 ~v0 ~v1 v2 v3 ~v4 ~v5 v6
  = du_'8799''7522''45'n_884 v2 v3 v6
du_'8799''7522''45'n_884 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_'8799''7522''45'n_884 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe
                       du_'8799''7522''45'k_870
                       (coe
                          MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v0)
                          (coe v1)))
             else coe
                    seq (coe v4)
                    (coe
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                       (coe v3)
                       (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values._≟ᵢ_
d__'8799''7522'__902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799''7522'__902 ~v0 ~v1 v2 v3 = du__'8799''7522'__902 v2 v3
du__'8799''7522'__902 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du__'8799''7522'__902 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_'8799''7522''45'n_884 (coe v2) (coe v4)
                    (coe
                       MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.Lam
d_Lam_912 a0 a1 a2 a3 a4 a5 a6 = ()
data T_Lam_912
  = C_c1_926 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 AgdaAny |
    C_cω_940 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 AgdaAny |
    C_cω'7580'_954 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556
                   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 AgdaAny
-- Once.LinCore.Core.Values.once-of
d_once'45'of_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lam_912 -> T_Lam_912
d_once'45'of_964 v0 ~v1 v2 v3 v4 v5 v6
  = du_once'45'of_964 v0 v2 v3 v4 v5 v6
du_once'45'of_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lam_912 -> T_Lam_912
du_once'45'of_964 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_cω_940 v6 v11 v12 v13
        -> coe
             C_c1_926 v6 v11
             (MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownω_2468
                (coe v0) (coe v6) (coe v2) (coe v3) (coe v4) (coe v12))
             (MAlonzo.Code.Once.LinCore.Core.Syntax.d_own'45'gdb_2498
                (coe v0) (coe v6) (coe v1) (coe v2) (coe v3) (coe v4) (coe v12)
                (coe v13))
      C_cω'7580'_954 v6 v11 v12 v13 -> coe C_c1_926 v6 v11 v12 v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.MV
d_MV_978 a0 a1 a2 = ()
data T_MV_978
  = C_mone_980 | C_mpair_986 T_MV_978 T_MV_978 |
    C_minl_992 T_MV_978 | C_minr_998 T_MV_978 | C_mbase_1002 AgdaAny |
    C_mmu_1006 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 T_MV_978 |
    C_mct_1012 T_MV_978 |
    C_mfn_1024 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 T_Lam_912 T_MV_978 |
    C_mnu_1030 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 T_MV_978
-- Once.LinCore.Core.Values.mvF
d_mvF_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> T_MV_978
d_mvF_1034 ~v0 ~v1 v2 v3 = du_mvF_1034 v2 v3
du_mvF_1034 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> T_MV_978
du_mvF_1034 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_funit_14
        -> coe C_mone_980
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fw_18 v2
        -> coe C_mbase_1002 v1
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'42'__20 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    C_mpair_986 (coe du_mvF_1034 (coe v2) (coe v4))
                    (coe du_mvF_1034 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'43'__22 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe C_minl_992 (coe du_mvF_1034 (coe v2) (coe v4))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe C_minr_998 (coe du_mvF_1034 (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.TEv
d_TEv_1062 a0 a1 = ()
data T_TEv_1062 = C_tnew_1064 Integer | C_tdel_1066 Integer
-- Once.LinCore.Core.Values.Ev
d_Ev_1068 a0 a1 = ()
data T_Ev_1068
  = C_alloc_1070 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_free_1072 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_peek_1074 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_io_1078 MAlonzo.Code.Once.IR.Semantics.Trace.T_CallOp_58 AgdaAny
              AgdaAny |
    C_stp_1082 MAlonzo.Code.Once.IR.Semantics.Trace.T_HaltOp_78
               AgdaAny |
    C_tmp_1084 T_TEv_1062
-- Once.LinCore.Core.Values.Trace
d_Trace_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Trace_1086 = erased
-- Once.LinCore.Core.Values.copy
d_copy_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_MV_978 -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_copy_1090 ~v0 ~v1 v2 v3 v4 = du_copy_1090 v2 v3 v4
du_copy_1090 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_MV_978 -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_copy_1090 v0 v1 v2
  = case coe v1 of
      C_mone_980
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_mpair_986 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mpair_986
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_copy_1090 (coe v7) (coe v5) (coe v2)))
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_copy_1090 (coe v8) (coe v6)
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                   (coe du_copy_1090 (coe v7) (coe v5) (coe v2)))))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                du_copy_1090 (coe v8) (coe v6)
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                      (coe du_copy_1090 (coe v7) (coe v5) (coe v2)))))))
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe du_copy_1090 (coe v7) (coe v5) (coe v2))))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   du_copy_1090 (coe v8) (coe v6)
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                         (coe du_copy_1090 (coe v7) (coe v5) (coe v2)))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_minl_992 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_minl_992
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_copy_1090 (coe v6) (coe v5) (coe v2))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_copy_1090 (coe v6) (coe v5) (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_minr_998 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_minr_998
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_copy_1090 (coe v7) (coe v5) (coe v2))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_copy_1090 (coe v7) (coe v5) (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_mbase_1002 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_mbase_1002 v4)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_mmu_1006 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mmu_1006
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe du_szμ_846 (coe v6))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   du_copy_1090
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                      (coe v0))
                                   (coe v5) (coe v2)))))
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_copy_1090
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                (coe v0))
                             (coe v5) (coe v2))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   du_copy_1090
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                      (coe v0))
                                   (coe v5) (coe v2)))))
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   du_copy_1090
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                      (coe v0))
                                   (coe v5) (coe v2))))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                C_alloc_1070
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                   (coe du_szμ_846 (coe v6))
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                         (coe
                                            du_copy_1090
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                               (coe v6) (coe v0))
                                            (coe v5) (coe v2))))))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_mct_1012 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mct_1012
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_copy_1090 (coe v7) (coe v5) (coe v2))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_copy_1090 (coe v7) (coe v5) (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_mfn_1024 v5 v8 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mfn_1024 v5
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe du_szc_850 (coe v5))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_copy_1090 (coe v5) (coe v10) (coe v2)))))
                v9
                (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe du_copy_1090 (coe v5) (coe v10) (coe v2))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   addInt (coe (1 :: Integer))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_copy_1090 (coe v5) (coe v10) (coe v2)))))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_copy_1090 (coe v5) (coe v10) (coe v2))))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         C_alloc_1070
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe du_szc_850 (coe v5))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                  (coe du_copy_1090 (coe v5) (coe v10) (coe v2))))))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      C_mnu_1030 v4 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mnu_1030 v4
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe du_szν_854 (coe v7) (coe v4))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   du_copy_1090
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614
                                         (coe v7) (coe v4))
                                      (coe v4))
                                   (coe v6) (coe v2)))))
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_copy_1090
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614 (coe v7)
                                   (coe v4))
                                (coe v4))
                             (coe v6) (coe v2))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   du_copy_1090
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614
                                         (coe v7) (coe v4))
                                      (coe v4))
                                   (coe v6) (coe v2)))))
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   du_copy_1090
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614
                                         (coe v7) (coe v4))
                                      (coe v4))
                                   (coe v6) (coe v2))))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                C_alloc_1070
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                   (coe du_szν_854 (coe v7) (coe v4))
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                         (coe
                                            du_copy_1090
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614
                                                  (coe v7) (coe v4))
                                               (coe v4))
                                            (coe v6) (coe v2))))))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.freeAll
d_freeAll_1194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_MV_978 -> [T_Ev_1068]
d_freeAll_1194 ~v0 ~v1 v2 v3 = du_freeAll_1194 v2 v3
du_freeAll_1194 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_MV_978 -> [T_Ev_1068]
du_freeAll_1194 v0 v1
  = case coe v1 of
      C_mone_980 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_mpair_986 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe du_freeAll_1194 (coe v6) (coe v4))
                    (coe du_freeAll_1194 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_minl_992 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v5 v6
               -> coe du_freeAll_1194 (coe v5) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_minr_998 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v5 v6
               -> coe du_freeAll_1194 (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_mbase_1002 v3 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_mmu_1006 v3 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe C_free_1072 (coe v3))
                    (coe
                       du_freeAll_1194
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
                          (coe v0))
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_mct_1012 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v5 v6
               -> coe du_freeAll_1194 (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_mfn_1024 v4 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe C_free_1072 (coe v7)) (coe du_freeAll_1194 (coe v4) (coe v9))
      C_mnu_1030 v3 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe C_free_1072 (coe v4))
                    (coe
                       du_freeAll_1194
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1614 (coe v6)
                             (coe v3))
                          (coe v3))
                       (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.tag
d_tag_1228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_MV_978 -> T_MV_978
d_tag_1228 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_tag_1228 v4 v5
du_tag_1228 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_MV_978 -> T_MV_978
du_tag_1228 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe C_mct_1012 v1
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
        -> case coe v1 of
             C_minl_992 v6 -> coe C_minl_992 (coe du_tag_1228 (coe v2) (coe v6))
             C_minr_998 v6 -> coe C_minr_998 (coe du_tag_1228 (coe v3) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
        -> case coe v1 of
             C_mpair_986 v6 v7
               -> coe
                    C_mpair_986 (coe du_tag_1228 (coe v2) (coe v6))
                    (coe du_tag_1228 (coe v3) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.PwAt
d_PwAt_1262 a0 a1 = ()
data T_PwAt_1262
  = C_constructor_1368 (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> () -> AgdaAny -> AgdaAny)
                       (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
                        MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
                        MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
                        MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
                        MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                        T_Lam_912 -> () -> AgdaAny -> AgdaAny)
                       (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
                        MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> () -> AgdaAny -> AgdaAny)
-- Once.LinCore.Core.Values.PwAt.atμ
d_atμ_1316 ::
  T_PwAt_1262 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> () -> ()
d_atμ_1316 = erased
-- Once.LinCore.Core.Values.PwAt.atfn
d_atfn_1328 ::
  T_PwAt_1262 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Lam_912 -> () -> ()
d_atfn_1328 = erased
-- Once.LinCore.Core.Values.PwAt.atν
d_atν_1330 ::
  T_PwAt_1262 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> () -> ()
d_atν_1330 = erased
-- Once.LinCore.Core.Values.PwAt.unμ
d_unμ_1338 ::
  T_PwAt_1262 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> () -> AgdaAny -> AgdaAny
d_unμ_1338 v0
  = case coe v0 of
      C_constructor_1368 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.PwAt.unfn
d_unfn_1356 ::
  T_PwAt_1262 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Lam_912 -> () -> AgdaAny -> AgdaAny
d_unfn_1356 v0
  = case coe v0 of
      C_constructor_1368 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.PwAt.unν
d_unν_1366 ::
  T_PwAt_1262 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> () -> AgdaAny -> AgdaAny
d_unν_1366 v0
  = case coe v0 of
      C_constructor_1368 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.Pw
d_Pw_1372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_PwAt_1262 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_MV_978 -> ()
d_Pw_1372 = erased
-- Once.LinCore.Core.Values.pw-tag
d_pw'45'tag_1432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_PwAt_1262 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_MV_978 -> AgdaAny -> AgdaAny
d_pw'45'tag_1432 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6
  = du_pw'45'tag_1432 v5 v6
du_pw'45'tag_1432 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_MV_978 -> AgdaAny -> AgdaAny
du_pw'45'tag_1432 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138 -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
        -> coe (\ v3 -> v3)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v2
        -> coe (\ v3 -> v3)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
        -> case coe v1 of
             C_minl_992 v6 -> coe (\ v7 -> coe du_pw'45'tag_1432 v2 v6 v7)
             C_minr_998 v6 -> coe (\ v7 -> coe du_pw'45'tag_1432 v3 v6 v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
        -> case coe v1 of
             C_mpair_986 v6 v7
               -> coe
                    (\ v8 ->
                       case coe v8 of
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                           -> coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                (coe du_pw'45'tag_1432 v2 v6 v9) (coe du_pw'45'tag_1432 v3 v7 v10)
                         _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.TL
d_TL_1498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_TL_1498 = erased
-- Once.LinCore.Core.Values.none
d_none_1500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> Integer
d_none_1500 ~v0 ~v1 ~v2 = du_none_1500
du_none_1500 :: Integer
du_none_1500 = coe (0 :: Integer)
-- Once.LinCore.Core.Values.δd
d_δd_1504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
d_δd_1504 ~v0 ~v1 ~v2 v3 = du_δd_1504 v3
du_δd_1504 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
du_δd_1504 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe seq (coe v2) (coe (1 :: Integer))
             else coe seq (coe v2) (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.δn
d_δn_1506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> Integer -> Integer
d_δn_1506 ~v0 ~v1 v2 v3 = du_δn_1506 v2 v3
du_δn_1506 :: Integer -> Integer -> Integer
du_δn_1506 v0 v1
  = coe
      du_δd_1504
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v0) (coe v1))
-- Once.LinCore.Core.Values.tstep
d_tstep_1512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Ev_1068 -> (Integer -> Integer) -> Integer -> Integer
d_tstep_1512 ~v0 ~v1 v2 v3 = du_tstep_1512 v2 v3
du_tstep_1512 ::
  T_Ev_1068 -> (Integer -> Integer) -> Integer -> Integer
du_tstep_1512 v0 v1
  = case coe v0 of
      C_alloc_1070 v2 -> coe v1
      C_free_1072 v2 -> coe v1
      C_peek_1074 v2 -> coe v1
      C_io_1078 v2 v3 v4 -> coe v1
      C_stp_1082 v2 v3 -> coe v1
      C_tmp_1084 v2
        -> case coe v2 of
             C_tnew_1064 v3
               -> coe
                    (\ v4 -> addInt (coe du_δn_1506 (coe v3) (coe v4)) (coe v1 v4))
             C_tdel_1066 v3
               -> coe
                    (\ v4 ->
                       coe
                         MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (coe v1 v4)
                         (coe du_δn_1506 (coe v3) (coe v4)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Values.tplay
d_tplay_1536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [T_Ev_1068] -> (Integer -> Integer) -> Integer -> Integer
d_tplay_1536 ~v0 ~v1 v2 v3 = du_tplay_1536 v2 v3
du_tplay_1536 ::
  [T_Ev_1068] -> (Integer -> Integer) -> Integer -> Integer
du_tplay_1536 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldl_230
      (coe (\ v2 v3 -> coe du_tstep_1512 (coe v3) (coe v2))) (coe v1)
      (coe v0)
-- Once.LinCore.Core.Values.tpre
d_tpre_1546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Ev_1068 -> (Integer -> Integer) -> ()
d_tpre_1546 = erased
-- Once.LinCore.Core.Values.TOK
d_TOK_1566 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [T_Ev_1068] -> (Integer -> Integer) -> ()
d_TOK_1566 = erased
-- Once.LinCore.Core.Values.TLeg
d_TLeg_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [T_Ev_1068] -> ()
d_TLeg_1572 = erased
-- Once.LinCore.Core.Values.TBal
d_TBal_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [T_Ev_1068] -> ()
d_TBal_1574 = erased
-- Once.LinCore.Core.Values.tmps
d_tmps_1582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [T_TEv_1062] -> [T_Ev_1068]
d_tmps_1582 ~v0 ~v1 = du_tmps_1582
du_tmps_1582 :: [T_TEv_1062] -> [T_Ev_1068]
du_tmps_1582
  = coe MAlonzo.Code.Data.List.Base.du_map_22 (coe C_tmp_1084)
