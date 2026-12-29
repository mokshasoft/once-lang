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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.OpView where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Prim
import qualified MAlonzo.Code.Once.Arith.SigOp.Compare
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Meaning
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.IsMul
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.LinCore.Words
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Arm.Recursion.OpView._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Sig
d_Sig_24 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.lit
d_lit_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> AgdaAny
d_lit_28 v0 ~v1 ~v2 = du_lit_28 v0
du_lit_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> AgdaAny
du_lit_28 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_lit_62 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.scod
d_scod_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_scod_30 ~v0 ~v1 ~v2 = du_scod_30
du_scod_30 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_scod_30 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_scod_700
-- Once.LinCore.VCode.Arm.Recursion.OpView._.sdom
d_sdom_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_32 ~v0 ~v1 ~v2 = du_sdom_32
du_sdom_32 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_32 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
-- Once.LinCore.VCode.Arm.Recursion.OpView._.toF
d_toF_36 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
d_toF_36 ~v0 ~v1 ~v2 = du_toF_36
du_toF_36 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
du_toF_36 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_toF_548
-- Once.LinCore.VCode.Arm.Recursion.OpView._.⌜_⌝
d_'8988'_'8989'_38 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_38 ~v0 ~v1 ~v2 = du_'8988'_'8989'_38
du_'8988'_'8989'_38 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_38
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Sig.info
d_info_42 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_42 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Sig.sA
d_sA_44 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_44 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Sig.sB
d_sB_46 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_46 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.opF
d_opF_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_opF_50 v0 v1 ~v2 = du_opF_50 v0 v1
du_opF_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_opF_50 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Core.Meaning.d_opF_798 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.MV
d_MV_54 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.mvF
d_mvF_66 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_mvF_66 ~v0 ~v1 ~v2 = du_mvF_66
du_mvF_66 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_mvF_66 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_mvF_1044
-- Once.LinCore.VCode.Arm.Recursion.OpView._.er
d_er_90 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
d_er_90 v0 v1 ~v2 = du_er_90 v0 v1
du_er_90 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
du_er_90 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.isAdd
d_isAdd_94 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isAdd_94 ~v0 ~v1 ~v2 = du_isAdd_94
du_isAdd_94 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isAdd_94
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536
-- Once.LinCore.VCode.Arm.Recursion.OpView._.isAddSem
d_isAddSem_96 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isAddSem_96 ~v0 ~v1 ~v2 = du_isAddSem_96
du_isAddSem_96 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isAddSem_96 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAddSem_1534 v2
-- Once.LinCore.VCode.Arm.Recursion.OpView._.isMul
d_isMul_98 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isMul_98 ~v0 ~v1 ~v2 = du_isMul_98
du_isMul_98 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isMul_98
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isMul_1546
-- Once.LinCore.VCode.Arm.Recursion.OpView._.isMulSem
d_isMulSem_100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isMulSem_100 ~v0 ~v1 ~v2 = du_isMulSem_100
du_isMulSem_100 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isMulSem_100 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isMulSem_1544 v2
-- Once.LinCore.VCode.Arm.Recursion.OpView._.IsAdd
d_IsAdd_104 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.IsMul
d_IsMul_120 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ
d_Univ_136 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.cts
d_cts_142 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_142 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.cts⊆
d_cts'8838'_144 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_144 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.keys
d_keys_146 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_146 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.lct
d_lct_148 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_148 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.nus
d_nus_150 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_150 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.obs
d_obs_152 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_152 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.ops
d_ops_154 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_154 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.tys
d_tys_156 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_156 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Univ.tys-cl
d_tys'45'cl_158 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_158 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.OpView._.opSig
d_opSig_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_opSig_164 ~v0 ~v1 ~v2 = du_opSig_164
du_opSig_164 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Maybe MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_opSig_164 = coe MAlonzo.Code.Once.LinCore.Lower.du_opSig_782
-- Once.LinCore.VCode.Arm.Recursion.OpView._.IsCmp
d_IsCmp_168 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.cmpView
d_cmpView_172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160
d_cmpView_172 ~v0 ~v1 ~v2 = du_cmpView_172
du_cmpView_172 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160
du_cmpView_172 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.du_cmpView_172
      v2
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Rel.VW
d_VW_196 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView._.Step.pureW
d_pureW_298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureW_298 ~v0 ~v1 ~v2 = du_pureW_298
du_pureW_298 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureW_298 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_pureW_534 v4
-- Once.LinCore.VCode.Arm.Recursion.OpView.normW
d_normW_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> Integer
d_normW_346 v0 ~v1 ~v2 = du_normW_346 v0
du_normW_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Integer
du_normW_346 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_norm_18
      (coe MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.OpView.add-comm
d_add'45'comm_356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd.T_IsAdd_20 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_add'45'comm_356 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.mul-comm
d_mul'45'comm_382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsMul.T_IsMul_20 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mul'45'comm_382 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.∧₁
d_'8743''8321'_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8321'_404 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.∧₂
d_'8743''8322'_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8322'_410 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.TS._.pureW
d_pureW_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureW_424 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pureW_424
du_pureW_424 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureW_424
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_pureW_534
-- Once.LinCore.VCode.Arm.Recursion.OpView.TS.testS
d_testS_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_testS_426 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_testS_426 v5
du_testS_426 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_testS_426 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.du_cmpS_176
         (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.du_pureW_534
         (coe
            MAlonzo.Code.Once.LinCore.Lower.du_opSig_782 (coe v0)
            (coe
               MAlonzo.Code.Once.Arith.SigOp.Compare.du_cmp'45'of_18
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_sem_118
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))))
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV._.VW
d_VW_446 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV._.pureW
d_pureW_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureW_470 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_pureW_470
du_pureW_470 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureW_470
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_pureW_534
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV._.testS
d_testS_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_testS_474 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_testS_474
du_testS_474 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_testS_474 = coe du_testS_426
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.res-b
d_res'45'b_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.Words.T_VW_2700 ->
  MAlonzo.Code.Once.LinCore.Words.T_VW_2700
d_res'45'b_488 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 ~v11 ~v12
               ~v13 v14
  = du_res'45'b_488 v9 v10 v14
du_res'45'b_488 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.LinCore.Words.T_VW_2700 ->
  MAlonzo.Code.Once.LinCore.Words.T_VW_2700
du_res'45'b_488 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v5
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990
               -> case coe v1 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v2
                    _ -> erased
             _ -> erased
      MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v5
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990
               -> case coe v1 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6 -> coe v2
                    _ -> erased
             _ -> erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.swap-add
d_swap'45'add_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd.T_IsAdd_20 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_swap'45'add_522 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                  ~v12 ~v13 ~v14 v15 ~v16 ~v17 ~v18
  = du_swap'45'add_522 v0 v11 v15
du_swap'45'add_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_swap'45'add_522 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v4)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012
                   (MAlonzo.Code.Once.LinCore.Core.Syntax.d_lit_62
                      (coe v0) (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
                      (coe v1))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe (\ v5 v6 v7 -> v7)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.swap-mul
d_swap'45'mul_562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsMul.T_IsMul_20 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_swap'45'mul_562 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                  ~v12 ~v13 ~v14 v15 ~v16 ~v17 ~v18
  = du_swap'45'mul_562 v0 v11 v15
du_swap'45'mul_562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_swap'45'mul_562 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v4)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012
                   (MAlonzo.Code.Once.LinCore.Core.Syntax.d_lit_62
                      (coe v0) (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
                      (coe v1))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe (\ v5 v6 v7 -> v7)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.SwapT
d_SwapT_578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()
d_SwapT_578 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.swap-a
d_swap'45'a_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd.T_IsAdd_20 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_swap'45'a_614 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
                v13 ~v14
  = du_swap'45'a_614 v0 v11 v12 v13
du_swap'45'a_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd.T_IsAdd_20 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_swap'45'a_614 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
        -> coe
             (\ v6 v7 v8 v9 v10 v11 v12 v13 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v6 v7
        -> case coe v6 of
             MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
               -> coe
                    (\ v10 v11 v12 v13 v14 v15 v16 v17 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
               -> coe
                    (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
               -> coe
                    (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
               -> case coe v7 of
                    MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
                      -> coe
                           (\ v10 v11 v12 v13 v14 v15 v16 v17 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
                      -> coe
                           (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
                      -> coe
                           (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
                             -> coe
                                  (\ v10 v11 v12 v13 v14 v15 v16 v17 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
                             -> coe
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
                             -> coe
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                             -> coe
                                  seq (coe v3)
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     coe du_swap'45'add_522 (coe v0) v8 v12)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
                             -> coe
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v10 v11
                             -> coe
                                  (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v10 v11
                             -> coe
                                  (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
                      -> coe
                           (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v10 v11
                      -> coe
                           (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v10 v11
                      -> coe
                           (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                              MAlonzo.RTE.mazUnreachableError)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
               -> coe
                    (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v10 v11
               -> coe
                    (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v10 v11
               -> coe
                    (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                       MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v6 v7
        -> coe
             (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.swap-m
d_swap'45'm_636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsMul.T_IsMul_20 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_swap'45'm_636 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
                v13 ~v14
  = du_swap'45'm_636 v0 v11 v12 v13
du_swap'45'm_636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.IsMul.T_IsMul_20 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_swap'45'm_636 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
        -> coe
             (\ v6 v7 v8 v9 v10 v11 v12 v13 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
        -> coe
             (\ v4 v5 v6 v7 v8 v9 v10 v11 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v6 v7
        -> case coe v6 of
             MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
               -> coe
                    (\ v10 v11 v12 v13 v14 v15 v16 v17 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
               -> coe
                    (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
               -> coe
                    (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
               -> case coe v7 of
                    MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
                      -> coe
                           (\ v10 v11 v12 v13 v14 v15 v16 v17 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
                      -> coe
                           (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
                      -> coe
                           (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
                             -> coe
                                  (\ v10 v11 v12 v13 v14 v15 v16 v17 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
                             -> coe
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
                             -> coe
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                             -> coe
                                  seq (coe v3)
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     coe du_swap'45'mul_562 (coe v0) v8 v12)
                           MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
                             -> coe
                                  (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v10 v11
                             -> coe
                                  (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v10 v11
                             -> coe
                                  (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                                     MAlonzo.RTE.mazUnreachableError)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
                      -> coe
                           (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v10 v11
                      -> coe
                           (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                              MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v10 v11
                      -> coe
                           (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                              MAlonzo.RTE.mazUnreachableError)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
               -> coe
                    (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v10 v11
               -> coe
                    (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                       MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v10 v11
               -> coe
                    (\ v12 v13 v14 v15 v16 v17 v18 v19 ->
                       MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v6 v7
        -> coe
             (\ v8 v9 v10 v11 v12 v13 v14 v15 ->
                MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.swap-by
d_swap'45'by_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_swap'45'by_660 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
                 v13 ~v14 ~v15 ~v16
  = du_swap'45'by_660 v0 v10 v11 v12 v13
du_swap'45'by_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Bool ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_swap'45'by_660 v0 v1 v2 v3 v4
  = if coe v4
      then coe
             du_swap'45'a_614 (coe v0) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd.du_isAdd'45'inv_32
                (coe v1))
      else coe
             du_swap'45'm_636 (coe v0) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.IsMul.du_isMul'45'inv_32
                (coe v1))
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.swapOp
d_swapOp_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_swapOp_680 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9
  = du_swapOp_680 v0 v7
du_swapOp_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_swapOp_680 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696 v2 v3 v4
        -> case coe v4 of
             MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 v5 v6 v7 v8
               -> coe
                    du_swap'45'by_660 (coe v0) (coe v6) (coe v7) (coe v8)
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAddSem_1534
                       (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.∨-r
d_'8744''45'r_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'r_696 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.cmpIs
d_cmpIs_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160
d_cmpIs_706 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10
  = du_cmpIs_706 v9
du_cmpIs_706 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160
du_cmpIs_706 v0
  = coe
      du_by_718
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.du_cmpView_172
         (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV._.by
d_by_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160
d_by_718 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
  = du_by_718 v11
du_by_718 ::
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160
du_by_718 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.TestV
d_TestV_724 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_TestV_724
  = C_constructor_772 MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8
                      (AgdaAny ->
                       MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
                        Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
                       [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
                       MAlonzo.Code.Once.LinCore.Words.T_VW_2700 ->
                       MAlonzo.Code.Once.LinCore.Words.T_VW_2700)
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.TestV.o
d_o_750 ::
  T_TestV_724 -> MAlonzo.Code.Once.Arith.SigOp.Compare.T_CmpAt_8
d_o_750 v0
  = case coe v0 of
      C_constructor_772 v1 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.TestV.ec
d_ec_752 ::
  T_TestV_724 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ec_752 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.TestV.pw
d_pw_754 ::
  T_TestV_724 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pw_754 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.TestV.nsw
d_nsw_756 ::
  T_TestV_724 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nsw_756 = erased
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.TestV.fv
d_fv_770 ::
  T_TestV_724 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.Words.T_VW_2700 ->
  MAlonzo.Code.Once.LinCore.Words.T_VW_2700
d_fv_770 v0
  = case coe v0 of
      C_constructor_772 v1 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.testV′
d_testV'8242'_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_TestV_724
d_testV'8242'_786 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11
                  v12 v13
  = du_testV'8242'_786 v10 v12 v13
du_testV'8242'_786 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Range.T_IsCmp_160 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_TestV_724
du_testV'8242'_786 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
        -> coe (\ v5 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
        -> coe (\ v3 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
        -> coe (\ v3 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
        -> coe (\ v3 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
        -> coe (\ v3 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
        -> coe (\ v7 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
               -> coe (\ v9 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
               -> case coe v6 of
                    MAlonzo.Code.Once.Spec.Type.C_b'45'var_92
                      -> coe (\ v9 -> MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
                      -> coe
                           seq (coe v2)
                           (case coe v0 of
                              MAlonzo.Code.Once.SigOp.Info.C_primV_96 v7
                                -> case coe v7 of
                                     MAlonzo.Code.Once.Arith.Prim.C_p'45'cmp_258 v8
                                       -> coe
                                            (\ v9 ->
                                               coe
                                                 C_constructor_772
                                                 (coe
                                                    MAlonzo.Code.Once.Arith.SigOp.Compare.C_int'45'c_10
                                                    (coe v8))
                                                 (\ v10 v11 v12 v13 v14 v15 v16 ->
                                                    coe du_res'45'b_488 (coe v13) (coe v10)))
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
                      -> coe (\ v7 -> MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                      -> coe (\ v7 -> MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
                      -> coe (\ v7 -> MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v9 v10
                      -> coe (\ v11 -> MAlonzo.RTE.mazUnreachableError)
                    MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v9 v10
                      -> coe (\ v11 -> MAlonzo.RTE.mazUnreachableError)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
               -> coe (\ v7 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
               -> coe (\ v7 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
               -> coe (\ v7 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v9 v10
               -> coe (\ v11 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v9 v10
               -> coe (\ v11 -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.testV
d_testV_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_TestV_724
d_testV_802 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 = du_testV_802 v7
du_testV_802 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> T_TestV_724
du_testV_802 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696 v1 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 v4 v5 v6 v7
               -> coe du_testV'8242'_786 v5 v7 (coe du_cmpIs_706 (coe v5)) erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.OpView.OV.t≢f
d_t'8802'f_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'f_814 = erased
