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

module MAlonzo.Code.Once.LinCore.Core.Syntax where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Float.Word
import qualified MAlonzo.Code.Once.IR.Semantics.Iterative
import qualified MAlonzo.Code.Once.IR.Semantics.Polynomial
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.IR.Semantics.Value
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Polynomial
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word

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
-- Once.LinCore.Core.Syntax.lit
d_lit_62 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> AgdaAny
d_lit_62 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
        -> coe
             MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
             (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
             (coe v2)
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
        -> coe
             MAlonzo.Code.Once.Float.Word.d_round_58
             (coe MAlonzo.Code.Once.Spec.Numerics.d_float'45'format_16 (coe v0))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.block
d_block_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_block_70 ~v0 ~v1 v2 = du_block_70 v2
du_block_70 ::
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_block_70 v0
  = coe MAlonzo.Code.Once.IR.Semantics.Iterative.d_force_16 (coe v0)
-- Once.LinCore.Core.Syntax.⟦_⟧f
d_'10214'_'10215'f_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 -> ()
d_'10214'_'10215'f_72 = erased
-- Once.LinCore.Core.Syntax.bindT
d_bindT_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_bindT_78 ~v0 ~v1 ~v2 v3 v4 = du_bindT_78 v3 v4
du_bindT_78 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_bindT_78 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v2 -> coe v1 v2
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 (coe v2) (coe v3)
             (coe (\ v5 -> coe du_bindT_78 (coe v4 v5) (coe v1)))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v2 v3 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.fmapT
d_fmapT_104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  (AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_fmapT_104 ~v0 ~v1 ~v2 v3 v4 = du_fmapT_104 v3 v4
du_fmapT_104 ::
  (AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_fmapT_104 v0 v1
  = coe
      du_bindT_78 (coe v1)
      (coe
         (\ v2 ->
            coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v0 v2)))
-- Once.LinCore.Core.Syntax.embB
d_embB_114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_embB_114 ~v0 ~v1 v2 = du_embB_114 v2
du_embB_114 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_embB_114 v0
  = case coe v0 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v1
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v1))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v1 v2 v3
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 (coe v1) (coe v2)
             (coe (\ v4 -> coe du_embB_114 (coe v3 v4)))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v1 v2 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.emb
d_emb_132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_emb_132 ~v0 ~v1 v2 = du_emb_132 v2
du_emb_132 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_emb_132 v0
  = coe
      MAlonzo.Code.Once.IR.Semantics.Iterative.C_constructor_18
      (coe du_embB_114 (coe v0))
-- Once.LinCore.Core.Syntax.LF
d_LF_136 a0 = ()
data T_LF_136
  = C_Idf_138 | C_Kone_140 | C_Kzero_142 |
    C_Kb_144 MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 |
    C_Kμ_146 T_LF_136 | C__'8853'f__148 T_LF_136 T_LF_136 |
    C__'8855'f__150 T_LF_136 T_LF_136
-- Once.LinCore.Core.Syntax.Kd
d_Kd_152 a0 = ()
data T_Kd_152 = C_once_154 | C_many_156
-- Once.LinCore.Core.Syntax.Gr
d_Gr_158 a0 = ()
data T_Gr_158 = C_act_160 | C_eff_162
-- Once.LinCore.Core.Syntax.Mg
d_Mg_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Gr_158 -> () -> ()
d_Mg_164 = erased
-- Once.LinCore.Core.Syntax.up
d_up_174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Gr_158 ->
  () ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_up_174 ~v0 v1 ~v2 v3 = du_up_174 v1 v3
du_up_174 ::
  T_Gr_158 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_up_174 v0 v1
  = case coe v0 of
      C_act_160 -> coe du_emb_132 (coe v1)
      C_eff_162 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.LTy
d_LTy_180 a0 = ()
data T_LTy_180
  = C_One_182 | C_Zero_184 | C__'8855't__186 T_LTy_180 T_LTy_180 |
    C__'8853't__188 T_LTy_180 T_LTy_180 | C_Ct_190 Integer T_LTy_180 |
    C_Fn_192 T_Kd_152 T_Gr_158 T_LTy_180 T_LTy_180 |
    C_Nu_194 T_LF_136 | C_μt_196 T_LF_136 |
    C_Bt_198 MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
-- Once.LinCore.Core.Syntax.LF∙
d_LF'8729'_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> T_LTy_180 -> T_LTy_180
d_LF'8729'_200 ~v0 v1 v2 = du_LF'8729'_200 v1 v2
du_LF'8729'_200 :: T_LF_136 -> T_LTy_180 -> T_LTy_180
du_LF'8729'_200 v0 v1
  = case coe v0 of
      C_Idf_138 -> coe v1
      C_Kone_140 -> coe C_One_182
      C_Kzero_142 -> coe C_Zero_184
      C_Kb_144 v2 -> coe C_Bt_198 (coe v2)
      C_Kμ_146 v2 -> coe C_μt_196 (coe v2)
      C__'8853'f__148 v2 v3
        -> coe
             C__'8853't__188 (coe du_LF'8729'_200 (coe v2) (coe v1))
             (coe du_LF'8729'_200 (coe v3) (coe v1))
      C__'8855'f__150 v2 v3
        -> coe
             C__'8855't__186 (coe du_LF'8729'_200 (coe v2) (coe v1))
             (coe du_LF'8729'_200 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.FS
d_FS_228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> () -> ()
d_FS_228 = erased
-- Once.LinCore.Core.Syntax.Mu
d_Mu_232 a0 a1 = ()
newtype T_Mu_232 = C_inμ_262 AgdaAny
-- Once.LinCore.Core.Syntax.outμ
d_outμ_266 :: T_Mu_232 -> AgdaAny
d_outμ_266 v0
  = case coe v0 of
      C_inμ_262 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Nuᵐ
d_Nu'7504'_272 a0 a1 = ()
data T_Nu'7504'_272
  = C_constructor_280 MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
-- Once.LinCore.Core.Syntax.Nuᵐ.outν
d_outν_278 ::
  T_Nu'7504'_272 -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_outν_278 v0
  = case coe v0 of
      C_constructor_280 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.anaN
d_anaN_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> T_Nu'7504'_272
d_anaN_286 v0 v1 ~v2 v3 v4 = du_anaN_286 v0 v1 v3 v4
du_anaN_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> T_Nu'7504'_272
du_anaN_286 v0 v1 v2 v3
  = coe
      C_constructor_280
      (coe du_treeN_292 (coe v0) (coe v1) (coe v2) (coe v2 v3))
-- Once.LinCore.Core.Syntax.treeN
d_treeN_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_treeN_292 v0 v1 ~v2 v3 v4 = du_treeN_292 v0 v1 v3 v4
du_treeN_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_treeN_292 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 v4
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe du_mapN_300 (coe v0) (coe v1) (coe v1) (coe v2) (coe v4))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_call_120 (coe v4) (coe v5)
             (coe
                (\ v7 -> coe du_treeN_292 (coe v0) (coe v1) (coe v2) (coe v6 v7)))
      MAlonzo.Code.Once.IR.Semantics.Trace.C_halt_124 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.mapN
d_mapN_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  T_LF_136 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> AgdaAny
d_mapN_300 v0 v1 v2 ~v3 v4 v5 = du_mapN_300 v0 v1 v2 v4 v5
du_mapN_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  T_LF_136 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> AgdaAny
du_mapN_300 v0 v1 v2 v3 v4
  = case coe v2 of
      C_Idf_138 -> coe du_anaN_286 (coe v0) (coe v1) (coe v3) (coe v4)
      C_Kone_140 -> coe v4
      C_Kb_144 v5 -> coe v4
      C_Kμ_146 v5 -> coe v4
      C__'8853'f__148 v5 v6
        -> case coe v4 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe du_mapN_300 (coe v0) (coe v1) (coe v5) (coe v3) (coe v7))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe du_mapN_300 (coe v0) (coe v1) (coe v6) (coe v3) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      C__'8855'f__150 v5 v6
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_mapN_300 (coe v0) (coe v1) (coe v5) (coe v3) (coe v7))
                    (coe du_mapN_300 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.⟦_⟧
d_'10214'_'10215'_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> T_LTy_180 -> ()
d_'10214'_'10215'_398 = erased
-- Once.LinCore.Core.Syntax.coh
d_coh_430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> T_LTy_180 -> AgdaAny -> AgdaAny
d_coh_430 ~v0 v1 ~v2 v3 = du_coh_430 v1 v3
du_coh_430 :: T_LF_136 -> AgdaAny -> AgdaAny
du_coh_430 v0 v1
  = case coe v0 of
      C_Idf_138 -> coe v1
      C_Kone_140 -> coe v1
      C_Kb_144 v2 -> coe v1
      C_Kμ_146 v2 -> coe v1
      C__'8853'f__148 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe du_coh_430 (coe v2) (coe v4))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe du_coh_430 (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      C__'8855'f__150 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_coh_430 (coe v2) (coe v4))
                    (coe du_coh_430 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.coh⁻¹
d_coh'8315''185'_484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> T_LTy_180 -> AgdaAny -> AgdaAny
d_coh'8315''185'_484 ~v0 v1 ~v2 v3 = du_coh'8315''185'_484 v1 v3
du_coh'8315''185'_484 :: T_LF_136 -> AgdaAny -> AgdaAny
du_coh'8315''185'_484 v0 v1
  = case coe v0 of
      C_Idf_138 -> coe v1
      C_Kone_140 -> coe v1
      C_Kb_144 v2 -> coe v1
      C_Kμ_146 v2 -> coe v1
      C__'8853'f__148 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe du_coh'8315''185'_484 (coe v2) (coe v4))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe du_coh'8315''185'_484 (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      C__'8855'f__150 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_coh'8315''185'_484 (coe v2) (coe v4))
                    (coe du_coh'8315''185'_484 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.⌜_⌝
d_'8988'_'8989'_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 -> T_LTy_180
d_'8988'_'8989'_534 ~v0 v1 = du_'8988'_'8989'_534 v1
du_'8988'_'8989'_534 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 -> T_LTy_180
du_'8988'_'8989'_534 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_funit_14
        -> coe C_One_182
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fvoid_16
        -> coe C_Zero_184
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fw_18 v1
        -> coe C_Bt_198 (coe v1)
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'42'__20 v1 v2
        -> coe
             C__'8855't__186 (coe du_'8988'_'8989'_534 (coe v1))
             (coe du_'8988'_'8989'_534 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'43'__22 v1 v2
        -> coe
             C__'8853't__188 (coe du_'8988'_'8989'_534 (coe v1))
             (coe du_'8988'_'8989'_534 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.toF
d_toF_548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
d_toF_548 ~v0 v1 v2 = du_toF_548 v1 v2
du_toF_548 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
du_toF_548 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_funit_14 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fw_18 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'42'__20 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_toF_548 (coe v2) (coe v4))
                    (coe du_toF_548 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'43'__22 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe du_toF_548 (coe v2) (coe v4))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe du_toF_548 (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.fromF
d_fromF_578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
d_fromF_578 ~v0 v1 v2 = du_fromF_578 v1 v2
du_fromF_578 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
du_fromF_578 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_funit_14 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fw_18 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'42'__20 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_fromF_578 (coe v2) (coe v4))
                    (coe du_fromF_578 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'43'__22 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe du_fromF_578 (coe v2) (coe v4))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe du_fromF_578 (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.flat
d_flat_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_flat_608 ~v0 v1 v2 = du_flat_608 v1 v2
du_flat_608 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_flat_608 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
        -> coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_funit_14
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
        -> coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fvoid_16
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
        -> coe
             MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fw_18
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
        -> coe
             MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_fw_18
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52)
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'42'__20
                    (coe du_flat_608 (coe v6) (coe v4))
                    (coe du_flat_608 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v6 v7
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.FlatTypes.C__f'43'__22
                    (coe du_flat_608 (coe v6) (coe v4))
                    (coe du_flat_608 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.toV
d_toV_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> AgdaAny -> AgdaAny
d_toV_622 ~v0 v1 v2 = du_toV_622 v1 v2
du_toV_622 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> AgdaAny -> AgdaAny
du_toV_622 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
        -> coe (\ v2 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe
                    (\ v8 ->
                       case coe v8 of
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                           -> coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                (coe du_toV_622 v6 v4 v9) (coe du_toV_622 v7 v5 v10)
                         _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v6 v7
               -> coe
                    (\ v8 ->
                       case coe v8 of
                         MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
                           -> coe
                                MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe du_toV_622 v6 v4 v9)
                         MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
                           -> coe
                                MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe du_toV_622 v7 v5 v9)
                         _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.fromV
d_fromV_654 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> AgdaAny -> AgdaAny
d_fromV_654 ~v0 v1 v2 = du_fromV_654 v1 v2
du_fromV_654 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> AgdaAny -> AgdaAny
du_fromV_654 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
        -> coe (\ v2 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe (\ v2 -> v2)
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe
                    (\ v8 ->
                       case coe v8 of
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                           -> coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                (coe du_fromV_654 v6 v4 v9) (coe du_fromV_654 v7 v5 v10)
                         _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v6 v7
               -> coe
                    (\ v8 ->
                       case coe v8 of
                         MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
                           -> coe
                                MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                (coe du_fromV_654 v6 v4 v9)
                         MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
                           -> coe
                                MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                (coe du_fromV_654 v7 v5 v9)
                         _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Sig
d_Sig_682 a0 = ()
data T_Sig_682
  = C_sig_696 MAlonzo.Code.Once.Spec.Type.T_Ty_8
              MAlonzo.Code.Once.Spec.Type.T_Ty_8
              MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
-- Once.LinCore.Core.Syntax.Sig.sA
d_sA_690 :: T_Sig_682 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_690 v0
  = case coe v0 of
      C_sig_696 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Sig.sB
d_sB_692 :: T_Sig_682 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_692 v0
  = case coe v0 of
      C_sig_696 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Sig.info
d_info_694 ::
  T_Sig_682 -> MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_694 v0
  = case coe v0 of
      C_sig_696 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.sdom
d_sdom_698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Sig_682 -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_698 ~v0 v1 = du_sdom_698 v1
du_sdom_698 ::
  T_Sig_682 -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_698 v0
  = coe
      du_flat_608 (coe d_sA_690 (coe v0))
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe d_info_694 (coe v0)))
-- Once.LinCore.Core.Syntax.scod
d_scod_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Sig_682 -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_scod_700 ~v0 v1 = du_scod_700 v1
du_scod_700 ::
  T_Sig_682 -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_scod_700 v0
  = coe
      du_flat_608 (coe d_sB_692 (coe v0))
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_conB_122 (coe d_info_694 (coe v0)))
-- Once.LinCore.Core.Syntax.Sg
d_Sg_706 a0 = ()
data T_Sg_706
  = C_sg_728 T_Kd_152 T_Gr_158 T_LTy_180 T_LTy_180 T_LTy_180
-- Once.LinCore.Core.Syntax.Sg.kd
d_kd_718 :: T_Sg_706 -> T_Kd_152
d_kd_718 v0
  = case coe v0 of
      C_sg_728 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Sg.gr
d_gr_720 :: T_Sg_706 -> T_Gr_158
d_gr_720 v0
  = case coe v0 of
      C_sg_728 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Sg.env
d_env_722 :: T_Sg_706 -> T_LTy_180
d_env_722 v0
  = case coe v0 of
      C_sg_728 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Sg.dom
d_dom_724 :: T_Sg_706 -> T_LTy_180
d_dom_724 v0
  = case coe v0 of
      C_sg_728 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Sg.cod
d_cod_726 :: T_Sg_706 -> T_LTy_180
d_cod_726 v0
  = case coe v0 of
      C_sg_728 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Cx
d_Cx_730 a0 = ()
data T_Cx_730 = C_ε_732 | C__'9656'__734 T_Cx_730 T_Sg_706
-- Once.LinCore.Core.Syntax.len
d_len_736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 -> Integer
d_len_736 ~v0 v1 = du_len_736 v1
du_len_736 :: T_Cx_730 -> Integer
du_len_736 v0
  = case coe v0 of
      C_ε_732 -> coe (0 :: Integer)
      C__'9656'__734 v1 v2
        -> coe addInt (coe (1 :: Integer)) (coe du_len_736 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax._∋[_]_
d__'8715''91'_'93'__740 a0 a1 a2 a3 = ()
data T__'8715''91'_'93'__740
  = C_here_746 | C_there_756 T__'8715''91'_'93'__740
-- Once.LinCore.Core.Syntax.shapeF
d_shapeF_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> T_LF_136
d_shapeF_758 ~v0 v1 = du_shapeF_758 v1
du_shapeF_758 :: T_LF_136 -> T_LF_136
du_shapeF_758 v0
  = case coe v0 of
      C_Idf_138 -> coe v0
      C_Kone_140 -> coe v0
      C_Kzero_142 -> coe v0
      C_Kb_144 v1 -> coe v0
      C_Kμ_146 v1 -> coe C_Kone_140
      C__'8853'f__148 v1 v2
        -> coe
             C__'8853'f__148 (coe du_shapeF_758 (coe v1))
             (coe du_shapeF_758 (coe v2))
      C__'8855'f__150 v1 v2
        -> coe
             C__'8855'f__150 (coe du_shapeF_758 (coe v1))
             (coe du_shapeF_758 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.lentOn
d_lentOn_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool
d_lentOn_770 ~v0 = du_lentOn_770
du_lentOn_770 :: Bool
du_lentOn_770 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.LinCore.Core.Syntax.Hold
d_Hold_776 a0 a1 a2 a3 a4 = ()
data T_Hold_776 = C_owns_782 | C_borrows_784
-- Once.LinCore.Core.Syntax.algE
d_algE_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Hold_776 -> T_LTy_180
d_algE_794 ~v0 v1 v2 ~v3 ~v4 v5 = du_algE_794 v1 v2 v5
du_algE_794 :: T_LF_136 -> T_LTy_180 -> T_Hold_776 -> T_LTy_180
du_algE_794 v0 v1 v2
  = case coe v2 of
      C_owns_782 -> coe v1
      C_borrows_784
        -> coe
             C__'8855't__186
             (coe du_LF'8729'_200 (coe v0) (coe C_μt_196 (coe v0))) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.algF
d_algF_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Hold_776 -> T_LF_136
d_algF_810 ~v0 v1 ~v2 ~v3 ~v4 v5 = du_algF_810 v1 v5
du_algF_810 :: T_LF_136 -> T_Hold_776 -> T_LF_136
du_algF_810 v0 v1
  = case coe v1 of
      C_owns_782 -> coe v0
      C_borrows_784 -> coe du_shapeF_758 (coe v0)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Tm
d_Tm_818 a0 a1 a2 a3 a4 = ()
data T_Tm_818
  = C_lid_846 | C__'8728'l__856 T_LTy_180 T_Tm_818 T_Tm_818 |
    C__'8855'l__868 T_Tm_818 T_Tm_818 | C_ρl_874 | C_ρl'8315'_880 |
    C_lul_886 | C_lul'8315'_892 | C_lassoc_902 | C_lassoc'8315'_912 |
    C_lswap_920 | C_dup_926 | C_drop_932 | C_linl_940 | C_linr_948 |
    C_lcase_958 T_Tm_818 T_Tm_818 | C_lzero_964 | C_ldist_974 |
    C_lIn_980 | C_lOutμ_986 |
    C_lcata_1002 T_LF_136 T_LTy_180
                 MAlonzo.Code.Once.SourcePath.T_SrcPath_60 T_Hold_776 T_Tm_818 |
    C_lclo_1020 T_LF_136 Integer T_Kd_152 T_Gr_158 T_LTy_180 T_LTy_180
                T_LTy_180 T__'8715''91'_'93'__740 |
    C_lapp_1034 T_Gr_158 T__'8715''91'_'93'__740 |
    C_lend_1044 T_Tm_818 | C_blift_1052 T_Tm_818 |
    C_bfst_1062 T_Tm_818 | C_bsnd_1072 T_Tm_818 |
    C_bcaseE_1082 T_Tm_818 T_Tm_818 | C_bout_1090 T_Tm_818 |
    C_bcopy_1094 | C_bapp_1106 T_Gr_158 T__'8715''91'_'93'__740 |
    C_llam_1120 T_Tm_818 AgdaAny | C_llamω_1134 T_Tm_818 AgdaAny |
    C_lev_1144 | C_bev_1152 | C_llamω'7580'_1166 T_Tm_818 AgdaAny |
    C_levω_1176 | C_lunf_1184 | C_lout_1190 | C_lconst_1196 AgdaAny |
    C_lop_1202 T_Sig_682 | C_liter_1212 T_Tm_818 T_Blk_828
-- Once.LinCore.Core.Syntax.Blk
d_Blk_828 a0 a1 a2 a3 a4 a5 = ()
data T_Blk_828
  = C_k'45'id_1220 | C_k'45''8728'_1234 T_Blk_828 T_Blk_828 |
    C_k'45''8855'_1250 T_Blk_828 T_Blk_828 | C_k'45'ρ_1256 |
    C_k'45'ρ'8315'_1262 | C_k'45'lul_1268 | C_k'45'lul'8315'_1274 |
    C_k'45'assoc_1284 | C_k'45'assoc'8315'_1294 | C_k'45'swap_1302 |
    C_k'45'dup_1308 | C_k'45'drop_1314 | C_k'45'inl_1322 |
    C_k'45'inr_1330 | C_k'45'case_1344 T_Blk_828 T_Blk_828 |
    C_k'45'zero_1350 | C_k'45'dist_1360 | C_k'45'in_1366 |
    C_k'45'out_1372 | C_k'45'cata_1390 T_Blk_828 | C_k'45'clo_1410 |
    C_k'45'app_1424 | C_k'45'lend_1436 T_Blk_828 |
    C_k'45'lift_1446 T_Blk_828 | C_k'45'fst_1458 T_Blk_828 |
    C_k'45'snd_1470 T_Blk_828 | C_k'45'caseE_1484 T_Blk_828 T_Blk_828 |
    C_k'45'bout_1494 T_Blk_828 | C_k'45'copy_1498 | C_k'45'bapp_1510 |
    C_k'45'lam_1526 | C_k'45'lamω_1542 | C_k'45'ev_1550 |
    C_k'45'bev_1556 | C_k'45'lamω'7580'_1572 | C_k'45'evω_1580 |
    C_k'45'unf_1588 | C_k'45'nout_1594 | C_k'45'const_1602 |
    C_k'45'op_1608
-- Once.LinCore.Core.Syntax.Gd
d_Gd_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Gr_158 -> T_Tm_818 -> ()
d_Gd_838 = erased
-- Once.LinCore.Core.Syntax.LTm
d_LTm_1610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 -> T_LTy_180 -> T_LTy_180 -> ()
d_LTm_1610 = erased
-- Once.LinCore.Core.Syntax.Coalg
d_Coalg_1614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> T_LTy_180 -> T_LTy_180
d_Coalg_1614 ~v0 v1 v2 = du_Coalg_1614 v1 v2
du_Coalg_1614 :: T_LF_136 -> T_LTy_180 -> T_LTy_180
du_Coalg_1614 v0 v1
  = coe
      C_Fn_192 (coe C_many_156) (coe C_act_160) (coe v1)
      (coe du_LF'8729'_200 (coe v0) (coe v1))
-- Once.LinCore.Core.Syntax.strL
d_strL_1628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 -> T_LF_136 -> T_LF_136 -> T_LTy_180 -> T_Tm_818
d_strL_1628 ~v0 ~v1 v2 v3 v4 = du_strL_1628 v2 v3 v4
du_strL_1628 :: T_LF_136 -> T_LF_136 -> T_LTy_180 -> T_Tm_818
du_strL_1628 v0 v1 v2
  = case coe v1 of
      C_Idf_138
        -> coe
             C__'8728'l__856 (coe C__'8855't__186 (coe C_One_182) (coe v2))
             (coe
                C__'8855'l__868 (coe C_bsnd_1072 (coe C_bcopy_1094))
                (coe C_lid_846))
             (coe C_lul'8315'_892)
      C_Kone_140 -> coe C_lid_846
      C_Kzero_142 -> coe C_lid_846
      C_Kb_144 v3 -> coe C_lid_846
      C_Kμ_146 v3 -> coe C_lid_846
      C__'8853'f__148 v3 v4
        -> coe
             C_lcase_958
             (coe
                C__'8728'l__856
                (coe
                   du_LF'8729'_200 (coe v3)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v0) (coe v2)) (coe v2)))
                (coe C_linl_940) (coe du_strL_1628 (coe v0) (coe v3) (coe v2)))
             (coe
                C__'8728'l__856
                (coe
                   du_LF'8729'_200 (coe v4)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v0) (coe v2)) (coe v2)))
                (coe C_linr_948) (coe du_strL_1628 (coe v0) (coe v4) (coe v2)))
      C__'8855'f__150 v3 v4
        -> coe
             C__'8855'l__868 (coe du_strL_1628 (coe v0) (coe v3) (coe v2))
             (coe du_strL_1628 (coe v0) (coe v4) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.mapNu
d_mapNu_1678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 -> T_LF_136 -> T_LF_136 -> T_LTy_180 -> T_Tm_818
d_mapNu_1678 ~v0 ~v1 v2 v3 ~v4 = du_mapNu_1678 v2 v3
du_mapNu_1678 :: T_LF_136 -> T_LF_136 -> T_Tm_818
du_mapNu_1678 v0 v1
  = case coe v1 of
      C_Idf_138 -> coe C_lunf_1184
      C_Kone_140 -> coe C_lid_846
      C_Kzero_142 -> coe C_lid_846
      C_Kb_144 v2 -> coe C_lid_846
      C_Kμ_146 v2 -> coe C_lid_846
      C__'8853'f__148 v2 v3
        -> coe
             C_lcase_958
             (coe
                C__'8728'l__856
                (coe du_LF'8729'_200 (coe v2) (coe C_Nu_194 (coe v0)))
                (coe C_linl_940) (coe du_mapNu_1678 (coe v0) (coe v2)))
             (coe
                C__'8728'l__856
                (coe du_LF'8729'_200 (coe v3) (coe C_Nu_194 (coe v0)))
                (coe C_linr_948) (coe du_mapNu_1678 (coe v0) (coe v3)))
      C__'8855'f__150 v2 v3
        -> coe
             C__'8855'l__868 (coe du_mapNu_1678 (coe v0) (coe v2))
             (coe du_mapNu_1678 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.hasId
d_hasId_1720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> T_LF_136 -> Bool
d_hasId_1720 ~v0 v1 = du_hasId_1720 v1
du_hasId_1720 :: T_LF_136 -> Bool
du_hasId_1720 v0
  = case coe v0 of
      C_Idf_138 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Kone_140 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_Kzero_142 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_Kb_144 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_Kμ_146 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C__'8853'f__148 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe du_hasId_1720 (coe v1)) (coe du_hasId_1720 (coe v2))
      C__'8855'f__150 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe du_hasId_1720 (coe v1)) (coe du_hasId_1720 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.LoopL
d_LoopL_1734 a0 a1 = ()
data T_LoopL_1734 = C_l'45'list_1738 | C_l'45'nat_1740
-- Once.LinCore.Core.Syntax.loopP
d_loopP_1744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> Maybe T_LoopL_1734
d_loopP_1744 ~v0 v1 = du_loopP_1744 v1
du_loopP_1744 :: T_LF_136 -> Maybe T_LoopL_1734
du_loopP_1744 v0
  = case coe v0 of
      C_Idf_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_l'45'nat_1740)
      C_Kone_140 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_Kzero_142 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_Kb_144 v1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_Kμ_146 v1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C__'8853'f__148 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C__'8855'f__150 v1 v2
        -> case coe v1 of
             C_Idf_138 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_Kone_140 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_Kzero_142 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_Kb_144 v3
               -> case coe v2 of
                    C_Idf_138
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_l'45'list_1738)
                    C_Kone_140 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    C_Kzero_142 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    C_Kb_144 v4 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    C_Kμ_146 v4 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    C__'8853'f__148 v4 v5
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    C__'8855'f__150 v4 v5
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_Kμ_146 v3 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C__'8853'f__148 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C__'8855'f__150 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.loopL?
d_loopL'63'_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> Maybe T_LoopL_1734
d_loopL'63'_1804 ~v0 v1 = du_loopL'63'_1804 v1
du_loopL'63'_1804 :: T_LF_136 -> Maybe T_LoopL_1734
du_loopL'63'_1804 v0
  = case coe v0 of
      C_Idf_138 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_Kone_140 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_Kzero_142 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_Kb_144 v1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_Kμ_146 v1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C__'8853'f__148 v1 v2
        -> case coe v1 of
             C_Idf_138 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_Kone_140 -> coe du_loopP_1744 (coe v2)
             C_Kzero_142 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_Kb_144 v3 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_Kμ_146 v3 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C__'8853'f__148 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C__'8855'f__150 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      C__'8855'f__150 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.foldPick
d_foldPick_1842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> Maybe T_LoopL_1734
d_foldPick_1842 ~v0 v1 = du_foldPick_1842 v1
du_foldPick_1842 :: T_LF_136 -> Maybe T_LoopL_1734
du_foldPick_1842 v0 = coe du_loopL'63'_1804 (coe v0)
-- Once.LinCore.Core.Syntax.copyPick
d_copyPick_1848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 -> Maybe T_LoopL_1734
d_copyPick_1848 ~v0 v1 = du_copyPick_1848 v1
du_copyPick_1848 :: T_LF_136 -> Maybe T_LoopL_1734
du_copyPick_1848 v0 = coe du_loopL'63'_1804 (coe v0)
-- Once.LinCore.Core.Syntax.strO
d_strO_1860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 -> T_LF_136 -> T_LF_136 -> T_LTy_180 -> T_Tm_818
d_strO_1860 v0 v1 v2 v3 v4
  = case coe v3 of
      C_Idf_138 -> coe C_lid_846
      C_Kone_140
        -> coe
             C__'8728'l__856
             (coe
                C__'8855't__186 (coe C_One_182)
                (coe
                   du_LF'8729'_200 (coe v3)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4)) (coe v4))))
             (coe C_lul_886)
             (coe C__'8855'l__868 (coe C_drop_932) (coe C_lid_846))
      C_Kzero_142
        -> coe
             C__'8728'l__856
             (coe
                C__'8855't__186 (coe C_One_182)
                (coe
                   du_LF'8729'_200 (coe v3)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4)) (coe v4))))
             (coe C_lul_886)
             (coe C__'8855'l__868 (coe C_drop_932) (coe C_lid_846))
      C_Kb_144 v5
        -> coe
             C__'8728'l__856
             (coe
                C__'8855't__186 (coe C_One_182)
                (coe
                   du_LF'8729'_200 (coe v3)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4)) (coe v4))))
             (coe C_lul_886)
             (coe C__'8855'l__868 (coe C_drop_932) (coe C_lid_846))
      C_Kμ_146 v5
        -> coe
             C__'8728'l__856
             (coe
                C__'8855't__186 (coe C_One_182)
                (coe
                   du_LF'8729'_200 (coe v3)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4)) (coe v4))))
             (coe C_lul_886)
             (coe C__'8855'l__868 (coe C_drop_932) (coe C_lid_846))
      C__'8853'f__148 v5 v6
        -> coe
             C__'8728'l__856
             (coe
                C__'8853't__188
                (coe
                   C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4))
                   (coe du_LF'8729'_200 (coe v5) (coe v4)))
                (coe
                   C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4))
                   (coe du_LF'8729'_200 (coe v6) (coe v4))))
             (coe
                C_lcase_958
                (coe
                   C__'8728'l__856
                   (coe
                      du_LF'8729'_200 (coe v5)
                      (coe
                         C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4)) (coe v4)))
                   (coe C_linl_940)
                   (d_strO_1860 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4)))
                (coe
                   C__'8728'l__856
                   (coe
                      du_LF'8729'_200 (coe v6)
                      (coe
                         C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v4)) (coe v4)))
                   (coe C_linr_948)
                   (d_strO_1860 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))))
             (coe C_ldist_974)
      C__'8855'f__150 v5 v6
        -> coe
             d_strP_1872 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6) (coe v4)
             (coe du_hasId_1720 (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.strP
d_strP_1872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LF_136 -> T_LF_136 -> T_LF_136 -> T_LTy_180 -> Bool -> T_Tm_818
d_strP_1872 v0 v1 v2 v3 v4 v5 v6
  = if coe v6
      then coe
             C__'8728'l__856
             (coe
                C__'8855't__186
                (coe
                   du_LF'8729'_200 (coe v3)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5)) (coe v5)))
                (coe
                   C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5))
                   (coe du_LF'8729'_200 (coe v4) (coe v5))))
             (coe
                C__'8855'l__868 (coe C_lid_846)
                (d_strO_1860 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)))
             (coe
                C__'8728'l__856
                (coe
                   C__'8855't__186
                   (coe
                      C__'8855't__186
                      (coe
                         du_LF'8729'_200 (coe v3)
                         (coe
                            C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5)) (coe v5)))
                      (coe du_Coalg_1614 (coe v2) (coe v5)))
                   (coe du_LF'8729'_200 (coe v4) (coe v5)))
                (coe C_lassoc_902)
                (coe
                   C__'8728'l__856
                   (coe
                      C__'8855't__186
                      (coe
                         C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5))
                         (coe
                            du_LF'8729'_200 (coe v3)
                            (coe
                               C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5)) (coe v5))))
                      (coe du_LF'8729'_200 (coe v4) (coe v5)))
                   (coe C__'8855'l__868 (coe C_lswap_920) (coe C_lid_846))
                   (coe
                      C__'8728'l__856
                      (coe
                         C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5))
                         (coe
                            C__'8855't__186
                            (coe
                               du_LF'8729'_200 (coe v3)
                               (coe
                                  C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5)) (coe v5)))
                            (coe du_LF'8729'_200 (coe v4) (coe v5))))
                      (coe C_lassoc'8315'_912)
                      (coe
                         C_lend_1044
                         (coe
                            C__'8855'l__868 (coe du_strL_1628 (coe v2) (coe v3) (coe v5))
                            (coe C_lid_846))))))
      else coe
             C__'8728'l__856
             (coe
                C__'8855't__186
                (coe
                   C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5))
                   (coe du_LF'8729'_200 (coe v3) (coe v5)))
                (coe
                   du_LF'8729'_200 (coe v4)
                   (coe
                      C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5)) (coe v5))))
             (coe
                C__'8855'l__868
                (d_strO_1860 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
                (coe C_lid_846))
             (coe
                C__'8728'l__856
                (coe
                   C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5))
                   (coe
                      C__'8855't__186 (coe du_LF'8729'_200 (coe v3) (coe v5))
                      (coe
                         du_LF'8729'_200 (coe v4)
                         (coe
                            C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v5)) (coe v5)))))
                (coe C_lassoc'8315'_912)
                (coe
                   C_lend_1044
                   (coe
                      C__'8855'l__868 (coe C_lid_846)
                      (coe du_strL_1628 (coe v2) (coe v4) (coe v5)))))
-- Once.LinCore.Core.Syntax.obsT
d_obsT_1936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 -> T_LF_136 -> T_LTy_180 -> T_Tm_818
d_obsT_1936 v0 v1 v2 v3
  = coe
      C__'8728'l__856
      (coe
         du_LF'8729'_200 (coe v2)
         (coe
            C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v3)) (coe v3)))
      (coe du_mapNu_1678 (coe v2) (coe v2))
      (coe
         C__'8728'l__856
         (coe
            C__'8855't__186 (coe du_Coalg_1614 (coe v2) (coe v3))
            (coe du_LF'8729'_200 (coe v2) (coe v3)))
         (d_strO_1860 (coe v0) (coe v1) (coe v2) (coe v2) (coe v3))
         (coe C_lend_1044 (coe C_bsnd_1072 (coe C_bev_1152))))
-- Once.LinCore.Core.Syntax.cohc
d_cohc_1946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  T_LTy_180 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_cohc_1946 ~v0 v1 ~v2 v3 v4 = du_cohc_1946 v1 v3 v4
du_cohc_1946 ::
  T_LF_136 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_cohc_1946 v0 v1 v2
  = coe du_fmapT_104 (coe du_coh_430 (coe v0)) (coe v1 v2)
-- Once.LinCore.Core.Syntax.lana
d_lana_1966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  Integer ->
  T_LTy_180 ->
  T_LTy_180 -> T_LTy_180 -> T__'8715''91'_'93'__740 -> T_Tm_818
d_lana_1966 ~v0 ~v1 v2 v3 v4 ~v5 v6 = du_lana_1966 v2 v3 v4 v6
du_lana_1966 ::
  Integer ->
  T_LTy_180 -> T_LTy_180 -> T__'8715''91'_'93'__740 -> T_Tm_818
du_lana_1966 v0 v1 v2 v3
  = coe
      C_lclo_1020 (coe C_Idf_138) v0 (coe C_once_154) (coe C_act_160) v1
      (coe C_One_182) v2 v3
-- Once.LinCore.Core.Syntax.lobs
d_lobs_1980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  T_Cx_730 ->
  Integer ->
  T_LTy_180 -> T_LTy_180 -> T__'8715''91'_'93'__740 -> T_Tm_818
d_lobs_1980 ~v0 v1 ~v2 v3 v4 ~v5 v6 = du_lobs_1980 v1 v3 v4 v6
du_lobs_1980 ::
  T_LF_136 ->
  Integer -> T_LTy_180 -> T__'8715''91'_'93'__740 -> T_Tm_818
du_lobs_1980 v0 v1 v2 v3
  = coe
      C__'8728'l__856 (coe du_LF'8729'_200 (coe v0) (coe v2))
      (coe
         C_lclo_1020 v0 v1 (coe C_once_154) (coe C_act_160) v2
         (coe C_One_182) (coe du_LF'8729'_200 (coe v0) (coe v2)) v3)
      (coe
         C__'8728'l__856
         (coe
            C__'8855't__186 (coe C_Ct_190 (coe v1) (coe v2)) (coe C_One_182))
         (coe C_lapp_1034 (coe C_act_160) v3) (coe C_ρl'8315'_880))
-- Once.LinCore.Core.Syntax.k-obs
d_k'45'obs_1998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_LF_136 ->
  T_Cx_730 ->
  Integer ->
  T_LTy_180 -> T_LTy_180 -> T__'8715''91'_'93'__740 -> T_Blk_828
d_k'45'obs_1998 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_k'45'obs_1998
du_k'45'obs_1998 :: T_Blk_828
du_k'45'obs_1998
  = coe
      C_k'45''8728'_1234 (coe C_k'45'clo_1410)
      (coe
         C_k'45''8728'_1234 (coe C_k'45'app_1424) (coe C_k'45'ρ'8315'_1262))
-- Once.LinCore.Core.Syntax.cin
d_cin_2014 ::
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Tm_818
d_cin_2014 ~v0 v1 v2 ~v3 v4 = du_cin_2014 v1 v2 v4
du_cin_2014 :: T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Tm_818
du_cin_2014 v0 v1 v2
  = coe
      C__'8728'l__856 (coe C__'8855't__186 (coe v0) (coe v1))
      (coe C_blift_1052 v2)
      (coe
         C__'8728'l__856 (coe C__'8855't__186 (coe C_One_182) (coe v1))
         (coe C__'8855'l__868 (coe C_bcopy_1094) (coe C_lid_846))
         (coe C_lul'8315'_892))
-- Once.LinCore.Core.Syntax.k-cin
d_k'45'cin_2028 ::
  T_Cx_730 ->
  T_LTy_180 ->
  T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Blk_828 -> T_Blk_828
d_k'45'cin_2028 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'cin_2028 v5
du_k'45'cin_2028 :: T_Blk_828 -> T_Blk_828
du_k'45'cin_2028 v0
  = coe
      C_k'45''8728'_1234 (coe C_k'45'lift_1446 v0)
      (coe
         C_k'45''8728'_1234
         (coe
            C_k'45''8855'_1250 (coe C_k'45'copy_1498) (coe C_k'45'id_1220))
         (coe C_k'45'lul'8315'_1274))
-- Once.LinCore.Core.Syntax.ownBg
d_ownBg_2040 ::
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Tm_818
d_ownBg_2040 ~v0 v1 ~v2 v3 v4 = du_ownBg_2040 v1 v3 v4
du_ownBg_2040 :: T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Tm_818
du_ownBg_2040 v0 v1 v2
  = coe
      C__'8728'l__856 (coe C__'8855't__186 (coe v0) (coe v1))
      (coe
         C__'8728'l__856 (coe C__'8855't__186 (coe C_One_182) (coe v1))
         (coe C_lul_886)
         (coe C__'8855'l__868 (coe C_drop_932) (coe C_lid_846)))
      (coe C_lend_1044 (coe C_bsnd_1072 v2))
-- Once.LinCore.Core.Syntax.ownBg-gd
d_ownBg'45'gd_2056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_Gr_158 ->
  T_LTy_180 ->
  T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> AgdaAny -> AgdaAny
d_ownBg'45'gd_2056 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_ownBg'45'gd_2056 v2 v7
du_ownBg'45'gd_2056 :: T_Gr_158 -> AgdaAny -> AgdaAny
du_ownBg'45'gd_2056 v0 v1
  = case coe v0 of
      C_act_160
        -> coe
             C_k'45''8728'_1234
             (coe
                C_k'45''8728'_1234 (coe C_k'45'lul_1268)
                (coe
                   C_k'45''8855'_1250 (coe C_k'45'drop_1314) (coe C_k'45'id_1220)))
             (coe C_k'45'lend_1436 (coe C_k'45'snd_1470 v1))
      C_eff_162 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Own
d_Own_2074 a0 a1 a2 a3 a4 a5 = ()
data T_Own_2074
  = C_o'45'bg_2086 | C_o'45'ev_2094 | C_o'45'fst_2106 T_Own_2074 |
    C_o'45'snd_2118 T_Own_2074 |
    C_o'45'split_2134 T_Own_2074 T_Own_2074 |
    C_o'45'case_2148 T_Own_2074 T_Own_2074 |
    C_o'45'fork_2170 T_Own_2074 T_Own_2074 |
    C_o'45'lift_2184 T_Own_2074 | C_o'45'pre_2198 T_Own_2074
-- Once.LinCore.Core.Syntax.mixO
d_mixO_2210 ::
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Tm_818
d_mixO_2210 ~v0 v1 v2 v3 v4 = du_mixO_2210 v1 v2 v3 v4
du_mixO_2210 ::
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Tm_818
du_mixO_2210 v0 v1 v2 v3
  = coe
      C__'8728'l__856
      (coe
         C__'8855't__186 (coe v0)
         (coe
            C__'8855't__186 (coe v2) (coe C__'8855't__186 (coe v1) (coe v3))))
      (coe C_lassoc'8315'_912)
      (coe
         C__'8728'l__856
         (coe
            C__'8855't__186 (coe v0)
            (coe
               C__'8855't__186 (coe v1) (coe C__'8855't__186 (coe v2) (coe v3))))
         (coe
            C__'8855'l__868 (coe C_lid_846)
            (coe
               C__'8728'l__856
               (coe
                  C__'8855't__186 (coe C__'8855't__186 (coe v2) (coe v1)) (coe v3))
               (coe C_lassoc_902)
               (coe
                  C__'8728'l__856
                  (coe
                     C__'8855't__186 (coe C__'8855't__186 (coe v1) (coe v2)) (coe v3))
                  (coe C__'8855'l__868 (coe C_lswap_920) (coe C_lid_846))
                  (coe C_lassoc'8315'_912))))
         (coe C_lassoc_902))
-- Once.LinCore.Core.Syntax.k-mixO
d_k'45'mixO_2222 ::
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Blk_828
d_k'45'mixO_2222 ~v0 ~v1 ~v2 ~v3 ~v4 = du_k'45'mixO_2222
du_k'45'mixO_2222 :: T_Blk_828
du_k'45'mixO_2222
  = coe
      C_k'45''8728'_1234 (coe C_k'45'assoc'8315'_1294)
      (coe
         C_k'45''8728'_1234
         (coe
            C_k'45''8855'_1250 (coe C_k'45'id_1220)
            (coe
               C_k'45''8728'_1234 (coe C_k'45'assoc_1284)
               (coe
                  C_k'45''8728'_1234
                  (coe
                     C_k'45''8855'_1250 (coe C_k'45'swap_1302) (coe C_k'45'id_1220))
                  (coe C_k'45'assoc'8315'_1294))))
         (coe C_k'45'assoc_1284))
-- Once.LinCore.Core.Syntax.ownT
d_ownT_2234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 ->
  T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Own_2074 -> T_Tm_818
d_ownT_2234 ~v0 ~v1 v2 v3 v4 v5 v6 = du_ownT_2234 v2 v3 v4 v5 v6
du_ownT_2234 ::
  T_LTy_180 ->
  T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Own_2074 -> T_Tm_818
du_ownT_2234 v0 v1 v2 v3 v4
  = case coe v4 of
      C_o'45'bg_2086
        -> coe
             C__'8728'l__856 (coe C__'8855't__186 (coe v0) (coe v2))
             (coe
                C__'8728'l__856 (coe C__'8855't__186 (coe C_One_182) (coe v2))
                (coe C_lul_886)
                (coe C__'8855'l__868 (coe C_drop_932) (coe C_lid_846)))
             (coe C_lend_1044 (coe C_bsnd_1072 v3))
      C_o'45'ev_2094 -> coe C_levω_1176
      C_o'45'fst_2106 v10
        -> case coe v0 of
             C__'8855't__186 v11 v12
               -> case coe v3 of
                    C_bfst_1062 v17
                      -> coe
                           C__'8728'l__856 (coe C__'8855't__186 (coe v11) (coe v1))
                           (coe du_ownT_2234 (coe v11) (coe v1) (coe v2) (coe v17) (coe v10))
                           (coe
                              C__'8855'l__868
                              (coe
                                 C__'8728'l__856 (coe C__'8855't__186 (coe v11) (coe C_One_182))
                                 (coe C_ρl_874)
                                 (coe C__'8855'l__868 (coe C_lid_846) (coe C_drop_932)))
                              (coe C_lid_846))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'snd_2118 v10
        -> case coe v0 of
             C__'8855't__186 v11 v12
               -> case coe v3 of
                    C_bsnd_1072 v17
                      -> coe
                           C__'8728'l__856 (coe C__'8855't__186 (coe v12) (coe v1))
                           (coe du_ownT_2234 (coe v12) (coe v1) (coe v2) (coe v17) (coe v10))
                           (coe
                              C__'8855'l__868
                              (coe
                                 C__'8728'l__856 (coe C__'8855't__186 (coe C_One_182) (coe v12))
                                 (coe C_lul_886)
                                 (coe C__'8855'l__868 (coe C_drop_932) (coe C_lid_846)))
                              (coe C_lid_846))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'split_2134 v12 v13
        -> case coe v0 of
             C__'8855't__186 v14 v15
               -> case coe v3 of
                    C__'8728'l__856 v17 v20 v21
                      -> case coe v20 of
                           C_bfst_1062 v26
                             -> case coe v21 of
                                  C_bsnd_1072 v31
                                    -> coe
                                         C__'8728'l__856 (coe C__'8855't__186 (coe v14) (coe v17))
                                         (coe
                                            du_ownT_2234 (coe v14) (coe v17) (coe v2) (coe v26)
                                            (coe v12))
                                         (coe
                                            C__'8728'l__856
                                            (coe
                                               C__'8855't__186 (coe v14)
                                               (coe C__'8855't__186 (coe v15) (coe v1)))
                                            (coe
                                               C__'8855'l__868 (coe C_lid_846)
                                               (coe
                                                  du_ownT_2234 (coe v15) (coe v1) (coe v17)
                                                  (coe v31) (coe v13)))
                                            (coe C_lassoc_902))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'case_2148 v11 v12
        -> case coe v1 of
             C__'8853't__188 v13 v14
               -> case coe v3 of
                    C_lcase_958 v19 v20
                      -> coe
                           C__'8728'l__856
                           (coe
                              C__'8853't__188 (coe C__'8855't__186 (coe v0) (coe v13))
                              (coe C__'8855't__186 (coe v0) (coe v14)))
                           (coe
                              C_lcase_958
                              (coe du_ownT_2234 (coe v0) (coe v13) (coe v2) (coe v19) (coe v11))
                              (coe du_ownT_2234 (coe v0) (coe v14) (coe v2) (coe v20) (coe v12)))
                           (coe C_ldist_974)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'fork_2170 v15 v16
        -> case coe v0 of
             C__'8855't__186 v17 v18
               -> case coe v2 of
                    C__'8855't__186 v19 v20
                      -> case coe v3 of
                           C__'8728'l__856 v22 v25 v26
                             -> case coe v22 of
                                  C__'8855't__186 v27 v28
                                    -> case coe v25 of
                                         C__'8855'l__868 v34 v35
                                           -> case coe v34 of
                                                C_bfst_1062 v40
                                                  -> case coe v35 of
                                                       C_bsnd_1072 v45
                                                         -> coe
                                                              C__'8728'l__856
                                                              (coe
                                                                 C__'8855't__186
                                                                 (coe
                                                                    C__'8855't__186 (coe v17)
                                                                    (coe v27))
                                                                 (coe
                                                                    C__'8855't__186 (coe v18)
                                                                    (coe v28)))
                                                              (coe
                                                                 C__'8855'l__868
                                                                 (coe
                                                                    du_ownT_2234 (coe v17) (coe v27)
                                                                    (coe v19) (coe v40) (coe v15))
                                                                 (coe
                                                                    du_ownT_2234 (coe v18) (coe v28)
                                                                    (coe v20) (coe v45) (coe v16)))
                                                              (coe
                                                                 C__'8728'l__856
                                                                 (coe
                                                                    C__'8855't__186 (coe v0)
                                                                    (coe v22))
                                                                 (coe
                                                                    C__'8728'l__856
                                                                    (coe
                                                                       C__'8855't__186 (coe v17)
                                                                       (coe
                                                                          C__'8855't__186 (coe v27)
                                                                          (coe
                                                                             C__'8855't__186
                                                                             (coe v18) (coe v28))))
                                                                    (coe C_lassoc'8315'_912)
                                                                    (coe
                                                                       C__'8728'l__856
                                                                       (coe
                                                                          C__'8855't__186 (coe v17)
                                                                          (coe
                                                                             C__'8855't__186
                                                                             (coe v18) (coe v22)))
                                                                       (coe
                                                                          C__'8855'l__868
                                                                          (coe C_lid_846)
                                                                          (coe
                                                                             C__'8728'l__856
                                                                             (coe
                                                                                C__'8855't__186
                                                                                (coe
                                                                                   C__'8855't__186
                                                                                   (coe v27)
                                                                                   (coe v18))
                                                                                (coe v28))
                                                                             (coe C_lassoc_902)
                                                                             (coe
                                                                                C__'8728'l__856
                                                                                (coe
                                                                                   C__'8855't__186
                                                                                   (coe
                                                                                      C__'8855't__186
                                                                                      (coe v18)
                                                                                      (coe v27))
                                                                                   (coe v28))
                                                                                (coe
                                                                                   C__'8855'l__868
                                                                                   (coe C_lswap_920)
                                                                                   (coe C_lid_846))
                                                                                (coe
                                                                                   C_lassoc'8315'_912))))
                                                                       (coe C_lassoc_902)))
                                                                 (coe
                                                                    C_lend_1044
                                                                    (coe C_bsnd_1072 v26)))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'lift_2184 v11
        -> case coe v3 of
             C__'8728'l__856 v13 v16 v17
               -> case coe v16 of
                    C_blift_1052 v21
                      -> coe
                           C__'8728'l__856 v13 (coe C_blift_1052 v21)
                           (coe du_ownT_2234 (coe v0) (coe v1) (coe v13) (coe v17) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'pre_2198 v11
        -> case coe v3 of
             C__'8728'l__856 v13 v16 v17
               -> case coe v17 of
                    C_blift_1052 v21
                      -> coe
                           C__'8728'l__856 (coe C__'8855't__186 (coe v0) (coe v13))
                           (coe du_ownT_2234 (coe v0) (coe v13) (coe v2) (coe v16) (coe v11))
                           (coe C__'8855'l__868 (coe C_lid_846) (coe C_blift_1052 v21))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.own-blk
d_own'45'blk_2276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_LTy_180 -> T_Tm_818 -> T_Own_2074 -> T_Blk_828 -> T_Blk_828
d_own'45'blk_2276 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_own'45'blk_2276 v2 v3 v4 v5 v6 v7
du_own'45'blk_2276 ::
  T_LTy_180 ->
  T_LTy_180 ->
  T_LTy_180 -> T_Tm_818 -> T_Own_2074 -> T_Blk_828 -> T_Blk_828
du_own'45'blk_2276 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_o'45'bg_2086 -> coe du_ownBg'45'gd_2056 (coe C_act_160) (coe v5)
      C_o'45'ev_2094 -> coe seq (coe v5) (coe C_k'45'evω_1580)
      C_o'45'fst_2106 v11
        -> case coe v0 of
             C__'8855't__186 v12 v13
               -> case coe v3 of
                    C_bfst_1062 v18
                      -> case coe v5 of
                           C_k'45'fst_1458 v24
                             -> coe
                                  C_k'45''8728'_1234
                                  (coe
                                     du_own'45'blk_2276 (coe v12) (coe v1) (coe v2) (coe v18)
                                     (coe v11) (coe v24))
                                  (coe
                                     C_k'45''8855'_1250
                                     (coe
                                        C_k'45''8728'_1234 (coe C_k'45'ρ_1256)
                                        (coe
                                           C_k'45''8855'_1250 (coe C_k'45'id_1220)
                                           (coe C_k'45'drop_1314)))
                                     (coe C_k'45'id_1220))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'snd_2118 v11
        -> case coe v0 of
             C__'8855't__186 v12 v13
               -> case coe v3 of
                    C_bsnd_1072 v18
                      -> case coe v5 of
                           C_k'45'snd_1470 v24
                             -> coe
                                  C_k'45''8728'_1234
                                  (coe
                                     du_own'45'blk_2276 (coe v13) (coe v1) (coe v2) (coe v18)
                                     (coe v11) (coe v24))
                                  (coe
                                     C_k'45''8855'_1250
                                     (coe
                                        C_k'45''8728'_1234 (coe C_k'45'lul_1268)
                                        (coe
                                           C_k'45''8855'_1250 (coe C_k'45'drop_1314)
                                           (coe C_k'45'id_1220)))
                                     (coe C_k'45'id_1220))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'split_2134 v13 v14
        -> case coe v0 of
             C__'8855't__186 v15 v16
               -> case coe v3 of
                    C__'8728'l__856 v18 v21 v22
                      -> case coe v21 of
                           C_bfst_1062 v27
                             -> case coe v22 of
                                  C_bsnd_1072 v32
                                    -> case coe v5 of
                                         C_k'45''8728'_1234 v39 v40
                                           -> case coe v39 of
                                                C_k'45'fst_1458 v46
                                                  -> case coe v40 of
                                                       C_k'45'snd_1470 v52
                                                         -> coe
                                                              C_k'45''8728'_1234
                                                              (coe
                                                                 du_own'45'blk_2276 (coe v15)
                                                                 (coe v18) (coe v2) (coe v27)
                                                                 (coe v13) (coe v46))
                                                              (coe
                                                                 C_k'45''8728'_1234
                                                                 (coe
                                                                    C_k'45''8855'_1250
                                                                    (coe C_k'45'id_1220)
                                                                    (coe
                                                                       du_own'45'blk_2276 (coe v16)
                                                                       (coe v1) (coe v18) (coe v32)
                                                                       (coe v14) (coe v52)))
                                                                 (coe C_k'45'assoc_1284))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'case_2148 v12 v13
        -> case coe v1 of
             C__'8853't__188 v14 v15
               -> case coe v3 of
                    C_lcase_958 v20 v21
                      -> case coe v5 of
                           C_k'45'case_1344 v28 v29
                             -> coe
                                  C_k'45''8728'_1234
                                  (coe
                                     C_k'45'case_1344
                                     (coe
                                        du_own'45'blk_2276 (coe v0) (coe v14) (coe v2) (coe v20)
                                        (coe v12) (coe v28))
                                     (coe
                                        du_own'45'blk_2276 (coe v0) (coe v15) (coe v2) (coe v21)
                                        (coe v13) (coe v29)))
                                  (coe C_k'45'dist_1360)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'fork_2170 v16 v17
        -> case coe v0 of
             C__'8855't__186 v18 v19
               -> case coe v2 of
                    C__'8855't__186 v20 v21
                      -> case coe v3 of
                           C__'8728'l__856 v23 v26 v27
                             -> case coe v23 of
                                  C__'8855't__186 v28 v29
                                    -> case coe v26 of
                                         C__'8855'l__868 v35 v36
                                           -> case coe v35 of
                                                C_bfst_1062 v41
                                                  -> case coe v36 of
                                                       C_bsnd_1072 v46
                                                         -> case coe v5 of
                                                              C_k'45''8728'_1234 v53 v54
                                                                -> case coe v53 of
                                                                     C_k'45''8855'_1250 v62 v63
                                                                       -> case coe v62 of
                                                                            C_k'45'fst_1458 v69
                                                                              -> case coe v63 of
                                                                                   C_k'45'snd_1470 v75
                                                                                     -> coe
                                                                                          C_k'45''8728'_1234
                                                                                          (coe
                                                                                             C_k'45''8855'_1250
                                                                                             (coe
                                                                                                du_own'45'blk_2276
                                                                                                (coe
                                                                                                   v18)
                                                                                                (coe
                                                                                                   v28)
                                                                                                (coe
                                                                                                   v20)
                                                                                                (coe
                                                                                                   v41)
                                                                                                (coe
                                                                                                   v16)
                                                                                                (coe
                                                                                                   v69))
                                                                                             (coe
                                                                                                du_own'45'blk_2276
                                                                                                (coe
                                                                                                   v19)
                                                                                                (coe
                                                                                                   v29)
                                                                                                (coe
                                                                                                   v21)
                                                                                                (coe
                                                                                                   v46)
                                                                                                (coe
                                                                                                   v17)
                                                                                                (coe
                                                                                                   v75)))
                                                                                          (coe
                                                                                             C_k'45''8728'_1234
                                                                                             (coe
                                                                                                C_k'45''8728'_1234
                                                                                                (coe
                                                                                                   C_k'45'assoc'8315'_1294)
                                                                                                (coe
                                                                                                   C_k'45''8728'_1234
                                                                                                   (coe
                                                                                                      C_k'45''8855'_1250
                                                                                                      (coe
                                                                                                         C_k'45'id_1220)
                                                                                                      (coe
                                                                                                         C_k'45''8728'_1234
                                                                                                         (coe
                                                                                                            C_k'45'assoc_1284)
                                                                                                         (coe
                                                                                                            C_k'45''8728'_1234
                                                                                                            (coe
                                                                                                               C_k'45''8855'_1250
                                                                                                               (coe
                                                                                                                  C_k'45'swap_1302)
                                                                                                               (coe
                                                                                                                  C_k'45'id_1220))
                                                                                                            (coe
                                                                                                               C_k'45'assoc'8315'_1294))))
                                                                                                   (coe
                                                                                                      C_k'45'assoc_1284)))
                                                                                             (coe
                                                                                                C_k'45'lend_1436
                                                                                                (coe
                                                                                                   C_k'45'snd_1470
                                                                                                   v54)))
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'lift_2184 v12
        -> case coe v3 of
             C__'8728'l__856 v14 v17 v18
               -> case coe v5 of
                    C_k'45''8728'_1234 v25 v26
                      -> case coe v25 of
                           C_k'45'lift_1446 v31
                             -> coe
                                  C_k'45''8728'_1234 (coe C_k'45'lift_1446 v31)
                                  (coe
                                     du_own'45'blk_2276 (coe v0) (coe v1) (coe v14) (coe v18)
                                     (coe v12) (coe v26))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'pre_2198 v12
        -> case coe v3 of
             C__'8728'l__856 v14 v17 v18
               -> case coe v5 of
                    C_k'45''8728'_1234 v25 v26
                      -> case coe v26 of
                           C_k'45'lift_1446 v31
                             -> coe
                                  C_k'45''8728'_1234
                                  (coe
                                     du_own'45'blk_2276 (coe v0) (coe v14) (coe v2) (coe v17)
                                     (coe v12) (coe v25))
                                  (coe
                                     C_k'45''8855'_1250 (coe C_k'45'id_1220)
                                     (coe C_k'45'lift_1446 v31))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.own-gd
d_own'45'gd_2342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_Gr_158 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_LTy_180 -> T_Tm_818 -> T_Own_2074 -> AgdaAny -> AgdaAny
d_own'45'gd_2342 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_own'45'gd_2342 v2 v3 v4 v5 v6 v7 v8
du_own'45'gd_2342 ::
  T_Gr_158 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_LTy_180 -> T_Tm_818 -> T_Own_2074 -> AgdaAny -> AgdaAny
du_own'45'gd_2342 v0 v1 v2 v3 v4 v5 v6
  = case coe v0 of
      C_act_160
        -> coe
             du_own'45'blk_2276 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6)
      C_eff_162 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.LiftV
d_LiftV_2360 a0 a1 a2 a3 a4 a5 = ()
data T_LiftV_2360 = C_lv'45'lift_2372 | C_lv'45'other_2382
-- Once.LinCore.Core.Syntax.liftView
d_liftView_2394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_LiftV_2360
d_liftView_2394 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftView_2394 v5
du_liftView_2394 :: T_Tm_818 -> T_LiftV_2360
du_liftView_2394 v0
  = let v1 = coe C_lv'45'other_2382 in
    coe
      (case coe v0 of
         C_blift_1052 v5 -> coe C_lv'45'lift_2372
         _ -> coe v1)
-- Once.LinCore.Core.Syntax.ownOf
d_ownOf_2410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Own_2074
d_ownOf_2410 v0 v1 v2 v3 v4 v5
  = let v6 = coe C_o'45'bg_2086 in
    coe
      (case coe v5 of
         C__'8728'l__856 v8 v11 v12
           -> let v13
                    = d_ownSeq_2426
                        (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v4) (coe v11)
                        (coe v12) (coe du_liftView_2394 (coe v11))
                        (coe du_liftView_2394 (coe v12)) in
              coe
                (case coe v11 of
                   C__'8855'l__868 v19 v20
                     -> case coe v4 of
                          C__'8855't__186 v21 v22
                            -> case coe v8 of
                                 C__'8855't__186 v23 v24
                                   -> case coe v19 of
                                        C_bfst_1062 v29
                                          -> case coe v2 of
                                               C__'8855't__186 v30 v31
                                                 -> case coe v20 of
                                                      C_bsnd_1072 v36
                                                        -> coe
                                                             C_o'45'fork_2170
                                                             (d_ownOf_2410
                                                                (coe v0) (coe v1) (coe v30)
                                                                (coe v23) (coe v21) (coe v29))
                                                             (d_ownOf_2410
                                                                (coe v0) (coe v1) (coe v31)
                                                                (coe v24) (coe v22) (coe v36))
                                                      _ -> coe v13
                                               _ -> coe v13
                                        _ -> coe v13
                                 _ -> coe v13
                          _ -> coe v13
                   C_bfst_1062 v18
                     -> case coe v2 of
                          C__'8855't__186 v19 v20
                            -> case coe v12 of
                                 C_bsnd_1072 v25
                                   -> coe
                                        C_o'45'split_2134
                                        (d_ownOf_2410
                                           (coe v0) (coe v1) (coe v19) (coe v8) (coe v4) (coe v18))
                                        (d_ownOf_2410
                                           (coe v0) (coe v1) (coe v20) (coe v3) (coe v8) (coe v25))
                                 _ -> coe v13
                          _ -> coe v13
                   _ -> coe v13)
         C_lcase_958 v11 v12
           -> case coe v3 of
                C__'8853't__188 v13 v14
                  -> coe
                       C_o'45'case_2148
                       (d_ownOf_2410
                          (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
                       (d_ownOf_2410
                          (coe v0) (coe v1) (coe v2) (coe v14) (coe v4) (coe v12))
                _ -> coe v6
         C_bfst_1062 v11
           -> case coe v2 of
                C__'8855't__186 v12 v13
                  -> coe
                       C_o'45'fst_2106
                       (d_ownOf_2410
                          (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v11))
                _ -> coe v6
         C_bsnd_1072 v11
           -> case coe v2 of
                C__'8855't__186 v12 v13
                  -> coe
                       C_o'45'snd_2118
                       (d_ownOf_2410
                          (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
                _ -> coe v6
         C_bev_1152
           -> case coe v2 of
                C_Fn_192 v10 v11 v12 v13 -> coe C_o'45'ev_2094
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.Core.Syntax.ownSeq
d_ownSeq_2426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_Tm_818 -> T_Tm_818 -> T_LiftV_2360 -> T_LiftV_2360 -> T_Own_2074
d_ownSeq_2426 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v8 of
      C_lv'45'lift_2372
        -> coe
             C_o'45'lift_2184
             (d_ownOf_2410
                (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7))
      C_lv'45'other_2382
        -> case coe v9 of
             C_lv'45'lift_2372
               -> coe
                    C_o'45'pre_2198
                    (d_ownOf_2410
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             C_lv'45'other_2382 -> coe C_o'45'bg_2086
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.ownω
d_ownω_2468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 -> T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> T_Tm_818
d_ownω_2468 v0 v1 v2 v3 v4 v5
  = coe
      du_ownT_2234 (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         d_ownOf_2410 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
-- Once.LinCore.Core.Syntax.ownω-≡
d_ownω'45''8801'_2482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_LTy_180 ->
  T_Tm_818 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ownω'45''8801'_2482 = erased
-- Once.LinCore.Core.Syntax.own-gdb
d_own'45'gdb_2498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_Gr_158 ->
  T_LTy_180 ->
  T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> AgdaAny -> AgdaAny
d_own'45'gdb_2498 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_own'45'gd_2342 (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe
         d_ownOf_2410 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5) (coe v6))
      (coe v7)
-- Once.LinCore.Core.Syntax.cin-gd
d_cin'45'gd_2516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  T_Gr_158 ->
  T_LTy_180 ->
  T_LTy_180 -> T_LTy_180 -> T_Tm_818 -> AgdaAny -> AgdaAny
d_cin'45'gd_2516 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_cin'45'gd_2516 v2 v7
du_cin'45'gd_2516 :: T_Gr_158 -> AgdaAny -> AgdaAny
du_cin'45'gd_2516 v0 v1
  = case coe v0 of
      C_act_160
        -> coe
             C_k'45''8728'_1234 (coe C_k'45'lift_1446 v1)
             (coe
                C_k'45''8728'_1234
                (coe
                   C_k'45''8855'_1250 (coe C_k'45'copy_1498) (coe C_k'45'id_1220))
                (coe C_k'45'lul'8315'_1274))
      C_eff_162 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Syntax.Body
d_Body_2528 a0 a1 a2 = ()
data T_Body_2528
  = C_b1_2542 T_Tm_818 AgdaAny | C_bω_2554 T_Tm_818 AgdaAny
-- Once.LinCore.Core.Syntax.Defs
d_Defs_2556 a0 a1 = ()
data T_Defs_2556
  = C_ε_2558 | C__'9656'__2564 T_Defs_2556 T_Body_2528
-- Once.LinCore.Core.Syntax.Look
d_Look_2574 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_Look_2574
  = C_lk'45'here_2584 | C_lk'45'there_2606 T_Look_2574
-- Once.LinCore.Core.Syntax.Env
d_Env_2608 a0 a1 = ()
data T_Env_2608
  = C_ε_2610 |
    C__'9656'__2616 T_Env_2608 (AgdaAny -> AgdaAny -> AgdaAny)
-- Once.LinCore.Core.Syntax.lookup
d_lookup_2624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cx_730 ->
  Integer ->
  T_Sg_706 ->
  T_Env_2608 ->
  T__'8715''91'_'93'__740 -> AgdaAny -> AgdaAny -> AgdaAny
d_lookup_2624 ~v0 v1 ~v2 ~v3 v4 v5 = du_lookup_2624 v1 v4 v5
du_lookup_2624 ::
  T_Cx_730 ->
  T_Env_2608 ->
  T__'8715''91'_'93'__740 -> AgdaAny -> AgdaAny -> AgdaAny
du_lookup_2624 v0 v1 v2
  = case coe v1 of
      C_ε_2610 -> coe (\ v3 v4 -> MAlonzo.RTE.mazUnreachableError)
      C__'9656'__2616 v5 v6
        -> case coe v0 of
             C__'9656'__734 v7 v8
               -> case coe v2 of
                    C_here_746 -> coe v6
                    C_there_756 v13 -> coe du_lookup_2624 (coe v7) (coe v5) (coe v13)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
