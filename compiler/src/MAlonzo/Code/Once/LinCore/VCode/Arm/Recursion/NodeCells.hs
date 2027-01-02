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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeCells where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.All.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cells
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.FreeKeepsWords
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Words
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.LF
d_LF_28 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.LF∙
d_LF'8729'_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_30 ~v0 ~v1 ~v2 = du_LF'8729'_30
du_LF'8729'_30 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_30
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ
d_Univ_190 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.cty
d_cty_194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_194 ~v0 ~v1 ~v2 = du_cty_194
du_cty_194 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_194
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3074
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.cts
d_cts_198 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_198 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3132 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.cts⊆
d_cts'8838'_200 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_200 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3136 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.keys
d_keys_202 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_202 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3122 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.lct
d_lct_204 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_204 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3142 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.nus
d_nus_206 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_206 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3126 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.obs
d_obs_208 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_208 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3128 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.ops
d_ops_210 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_210 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3130 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.tys
d_tys_212 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_212 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3124 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Univ.tys-cl
d_tys'45'cl_214 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_214 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3140 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Id
d_Id_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Id_218 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.MV
d_MV_220 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.kidsOf
d_kidsOf_248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_248 v0 ~v1 ~v2 = du_kidsOf_248 v0
du_kidsOf_248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_248 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun
d_VFun_252 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun.arms
d_arms_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VRelW.VV
d_VV_280 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.VRelW.place
d_place_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_place_286 ~v0 ~v1 ~v2 = du_place_286
du_place_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_place_286 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 v3 v4
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.Flat
d_Flat_340 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.TC.tids
d_tids_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_tids_388 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cells.d_tids_620
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells._.cnt
d_cnt_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_cnt_564 ~v0 ~v1 ~v2 = du_cnt_564
du_cnt_564 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_cnt_564
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6524
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.VV
d_VV_592 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.place
d_place_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_place_594 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 = du_place_594
du_place_594 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_place_594
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells
d_Cells_634 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed
d_Freed_638 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.serials
d_serials_642 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer]
d_serials_642 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_serials_642
du_serials_642 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer]
du_serials_642
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells.c-below
d_c'45'below_646 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_c'45'below_646 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'below_4078
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells.c-live
d_c'45'live_648 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_c'45'live_648 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'live_4070
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells.c-pos
d_c'45'pos_650 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_c'45'pos_650 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'pos_4072
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells.c-uniq
d_c'45'uniq_652 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_c'45'uniq_652 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'uniq_4074
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed.f-M
d_f'45'M_656 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  Integer -> Bool
d_f'45'M_656 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_f'45'M_4130
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed.f-M-miss
d_f'45'M'45'miss_658 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'M'45'miss_658 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed.f-al
d_f'45'al_660 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'al_660 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed.f-hit
d_f'45'hit_662 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'hit_662 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed.f-hlt
d_f'45'hlt_664 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'hlt_664 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed.f-log
d_f'45'log_666 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'log_666 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Freed.f-miss
d_f'45'miss_668 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'miss_668 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Two.vn₁
d_vn'8321'_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_vn'8321'_694 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_vn'8321'_694
du_vn'8321'_694 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_vn'8321'_694 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
      v1 v2 v3 v4 v10 v11
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._._.tids
d_tids_744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_tids_744 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
           ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21
  = du_tids_744 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12
du_tids_744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_tids_744 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cells.d_tids_620
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.X₀
d_X'8320'_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_X'8320'_746 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14
              ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21
  = du_X'8320'_746
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21
du_X'8320'_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_X'8320'_746 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cells.d_tids_620
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8320'_1010
            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)))
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.X₁
d_X'8321'_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_X'8321'_748 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14
              ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21
  = du_X'8321'_748
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21
du_X'8321'_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_X'8321'_748 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cells.d_tids_620
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)))
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3
d_Cells3_758 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
             a16 a17 a18 a19 a20 a21 a22 a23 a24 a25
  = ()
data T_Cells3_758
  = C_constructor_808 MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
                      MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                      MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                      MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3.cι
d_cι_788 ::
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
d_cι_788 v0
  = case coe v0 of
      C_constructor_808 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3.c₀
d_c'8320'_790 ::
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
d_c'8320'_790 v0
  = case coe v0 of
      C_constructor_808 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3.c₁
d_c'8321'_792 ::
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
d_c'8321'_792 v0
  = case coe v0 of
      C_constructor_808 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3.dι₀
d_dι'8320'_796 ::
  T_Cells3_758 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_dι'8320'_796 v0
  = case coe v0 of
      C_constructor_808 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3.dι₁
d_dι'8321'_800 ::
  T_Cells3_758 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_dι'8321'_800 v0
  = case coe v0 of
      C_constructor_808 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3.d₀₁
d_d'8320''8321'_806 ::
  T_Cells3_758 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_d'8320''8321'_806 v0
  = case coe v0 of
      C_constructor_808 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.cells3
d_cells3_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048 ->
  T_Cells3_758
d_cells3_818 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14
             ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22 ~v23 v24 v25 v26
  = du_cells3_818
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21 v24 v25 v26
du_cells3_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048 ->
  T_Cells3_758
du_cells3_818 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16 v17 v18
  = coe
      C_constructor_808
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''8759'_562
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16)
               (coe v17))
            (coe v18)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''43''43'_528
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
               (coe
                  du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                  (coe v12) (coe v13) (coe v14) (coe v15)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''8759'_562
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16)
                        (coe v17))
                     (coe v18))))))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''43''43'_528
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
                  (coe
                     du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                     (coe v12) (coe v13) (coe v14) (coe v15)))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''8759'_562
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16)
                           (coe v17))
                        (coe v18)))))))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8315''737'_594
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
               (coe
                  du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                  (coe v12) (coe v13) (coe v14) (coe v15))))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''8759'_562
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16)
                     (coe v17))
                  (coe v18)))))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8315''691'_610
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
               (coe
                  du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                  (coe v12) (coe v13) (coe v14) (coe v15))))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''8759'_562
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16)
                     (coe v17))
                  (coe v18)))))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''43''43'_528
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
                  (coe
                     du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                     (coe v12) (coe v13) (coe v14) (coe v15)))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45''8759'_562
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16)
                           (coe v17))
                        (coe v18)))))))
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.ser-in
d_ser'45'in_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ser'45'in_872 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 v24 v25
  = du_ser'45'in_872 v24 v25
du_ser'45'in_872 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ser'45'in_872 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v4
        -> coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v4
        -> case coe v0 of
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54
                    (coe du_ser'45'in_872 (coe v6) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.swapD
d_swapD_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_swapD_892 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22 v23 v24
  = du_swapD_892 v22 v23 v24
du_swapD_892 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_swapD_892 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266 v1
      (\ v3 v4 ->
         coe
           MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266 v0
           (\ v5 v6 v7 ->
              coe
                MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436 v1
                (coe
                   MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436 v0 v2 v6)
                v4 erased))
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.keep1
d_keep1_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
d_keep1_922 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14 ~v15
            ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22 v23 ~v24 ~v25 ~v26 ~v27 v28 ~v29
            ~v30
  = du_keep1_922
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21 v23 v28
du_keep1_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4048
du_keep1_922 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45'keep_590
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
         (coe
            du_X'8321'_748 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
            (coe v12) (coe v13) (coe v14) (coe v15)))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (coe
            (\ v18 v19 ->
               coe
                 MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                 (\ v20 -> coe v19 erased)
                 (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
               (coe
                  du_X'8321'_748 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                  (coe v12) (coe v13) (coe v14) (coe v15))))
         (coe d_dι'8321'_800 (coe v17)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45'keep_590
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
            (coe
               du_X'8321'_748 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
               (coe v12) (coe v13) (coe v14) (coe v15)))
         (coe
            du_swapD_892
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
                  (coe
                     du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                     (coe v12) (coe v13) (coe v14) (coe v15))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
                  (coe
                     du_X'8321'_748 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                     (coe v12) (coe v13) (coe v14) (coe v15))))
            (coe d_d'8320''8321'_806 (coe v17)))
         (coe d_c'8321'_792 (coe v17)))
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.vv1
d_vv1_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616
d_vv1_954 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13
          v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22 v23 ~v24 v25 v26 ~v27
          ~v28 ~v29 v30 ~v31 ~v32
  = du_vv1_954 v11 v12 v13 v14 v20 v21 v23 v25 v26 v30
du_vv1_954 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616
du_vv1_954 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.FreeKeepsWords.du_vv'45'frame_1424
      (coe v6)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v8)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_366 (coe v8))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.FreeKeepsWords.du_vv'45'frame_1424
         (coe v6)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v7)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_366 (coe v7))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
         (coe v9))
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._._.off0
d_off0_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_off0_978 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14 ~v15
           ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22 v23 ~v24 v25 ~v26 ~v27 ~v28 v29
           v30 ~v31 ~v32 v33 v34 v35
  = du_off0_978
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21 v23 v25 v29
      v30 v33 v34 v35
du_off0_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_off0_978 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18 v19 v20 v21 v22
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
            (coe
               du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
               (coe v12) (coe v13) (coe v14) (coe v15))))
      (\ v23 v24 v25 ->
         coe
           MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436
           (coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
              (coe
                 MAlonzo.Code.Data.List.Base.du_map_22
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
                 (coe
                    du_X'8321'_748 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                    (coe v12) (coe v13) (coe v14) (coe v15))))
           (coe
              MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
                 (coe
                    MAlonzo.Code.Data.List.Base.du_map_22
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
                    (coe
                       du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                       (coe v12) (coe v13) (coe v14) (coe v15))))
              (d_d'8320''8321'_806 (coe v18)) v24)
           (coe
              du_ser'45'in_872
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cells.d_tids_620
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
                       (coe v10) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15))))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cnt'45'tids_696
                 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v16
                 (MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v17)))
                 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_366 (coe v17))
                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
                       (coe v10) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)))
                 v19 v20 v21 v22))
           erased)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._._.offι
d_offι_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_offι_994 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14 ~v15
           ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22 v23 ~v24 v25 ~v26 ~v27 ~v28 v29
           v30 ~v31 ~v32 v33 v34 v35
  = du_offι_994
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21 v23 v25 v29
      v30 v33 v34 v35
du_offι_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  T_Cells3_758 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_offι_994 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18 v19 v20 v21 v22
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
      (\ v23 ->
         coe
           MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436
           (coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3870
              (coe
                 MAlonzo.Code.Data.List.Base.du_map_22
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v16))
                 (coe
                    du_X'8321'_748 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                    (coe v12) (coe v13) (coe v14) (coe v15))))
           (d_dι'8321'_800 (coe v18))
           (coe
              du_ser'45'in_872
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cells.d_tids_620
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
                       (coe v10) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15))))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cnt'45'tids_696
                 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v16
                 (MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v17)))
                 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_366 (coe v17))
                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
                       (coe v10) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)))
                 v19 v20 v21 v22))
           erased)
      (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.frees0
d_frees0_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_frees0_1004 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14
              ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21 v22 v23
  = du_frees0_1004
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21 v22 v23
du_frees0_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_frees0_1004 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v16)
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v17))
         (coe
            du_X'8320'_746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
            (coe v12) (coe v13) (coe v14) (coe v15)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.Cells3O
d_Cells3O_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_Cells3O_1010 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.cells3O
d_cells3O_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny -> AgdaAny
d_cells3O_1032 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14
               ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21 v22 ~v23 ~v24 v25 v26 v27
  = du_cells3O_1032
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21 v22 v25 v26
      v27
du_cells3O_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny -> AgdaAny
du_cells3O_1032 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15 v16 v17 v18 v19
  = if coe v16
      then coe
             du_cells3_818 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13) (coe v14) (coe v15) (coe v17) (coe v18) (coe v19)
      else coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.dι₀O
d_dι'8320'O_1056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_dι'8320'O_1056 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22 ~v23 ~v24
                 ~v25 ~v26 v27
  = du_dι'8320'O_1056 v22 v27
du_dι'8320'O_1056 ::
  Bool ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_dι'8320'O_1056 v0 v1
  = if coe v0
      then coe d_dι'8320'_796 (coe v1)
      else coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.cιO
d_cιO_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  AgdaAny
d_cιO_1072 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22 ~v23 v24 v25 ~v26
           ~v27 v28 ~v29
  = du_cιO_1072 v22 v24 v25 v28
du_cιO_1072 ::
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny -> AgdaAny
du_cιO_1072 v0 v1 v2 v3
  = if coe v0
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.KidCells.du_cells'45'keep_590
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v1)
                   (coe v2))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                (d_dι'8320'_796 (coe v3))
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
             (coe d_cι_788 (coe v3))
      else coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.c₀O
d_c'8320'O_1088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny -> AgdaAny
d_c'8320'O_1088 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22 ~v23 ~v24
                ~v25 ~v26 v27
  = du_c'8320'O_1088 v22 v27
du_c'8320'O_1088 :: Bool -> AgdaAny -> AgdaAny
du_c'8320'O_1088 v0 v1
  = if coe v0
      then coe d_c'8320'_790 (coe v1)
      else coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.freeι
d_freeι_1092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_freeι_1092 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22 v23 v24
  = du_freeι_1092 v22 v23 v24
du_freeι_1092 ::
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_freeι_1092 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1606 (coe v1)
            (coe v2))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.keep1O
d_keep1O_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  AgdaAny
d_keep1O_1114 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14
              ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21 v22 ~v23 v24 ~v25 ~v26 ~v27 ~v28
              v29 ~v30 ~v31
  = du_keep1O_1114
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v20 v21 v22 v24 v29
du_keep1O_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  AgdaAny -> AgdaAny
du_keep1O_1114 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17 v18
  = if coe v16
      then coe
             du_keep1_922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13) (coe v14) (coe v15) (coe v17) (coe v18)
      else coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
-- Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs._.vv1O
d_vv1O_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4088 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616
d_vv1O_1138 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
            v13 v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21 v22 ~v23 v24 ~v25 v26 v27
            ~v28 ~v29 ~v30 v31 ~v32 ~v33
  = du_vv1O_1138 v11 v12 v13 v14 v20 v21 v22 v24 v26 v27 v31
du_vv1O_1138 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1760 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1616
du_vv1O_1138 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = if coe v6
      then coe
             du_vv1_954 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v7) (coe v8) (coe v9) (coe v10)
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Sim.FreeKeepsWords.du_vv'45'frame_1424
             (coe v7)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v9)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_366 (coe v9))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
                   (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Sim.FreeKeepsWords.du_vv'45'frame_1424
                (coe v7)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v8)))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_366 (coe v8))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Kids.du_vn'8321'_1012
                      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
                (coe v10))
