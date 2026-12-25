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

module MAlonzo.Code.Once.LinCore.VCode.Emit.StraightPost where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Slot
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.Lit
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Emit.StraightPost._.Step.Mem
d_Mem_22 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Emit.StraightPost._.Step.Mem.alloc
d_alloc_108 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_108 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.Step.Mem.loc
d_loc_110 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_110 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.Pub
d_Pub_114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> ()
d_Pub_114 = erased
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.MemRel
d_MemRel_122 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.cur
d_cur_126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 -> AgdaAny
d_cur_126 ~v0 ~v1 = du_cur_126
du_cur_126 ::
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 -> AgdaAny
du_cur_126 v0 v1
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.du_cur_170 v1
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.MemRel.al-eq
d_al'45'eq_132 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_al'45'eq_132 = erased
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.MemRel.flt-eq
d_flt'45'eq_134 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flt'45'eq_134 = erased
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.MemRel.hlt-eq
d_hlt'45'eq_136 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hlt'45'eq_136 = erased
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.MemRel.lft-eq
d_lft'45'eq_138 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lft'45'eq_138 = erased
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.MemRel.log-eq
d_log'45'eq_140 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_log'45'eq_140 = erased
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.MemRel.pub
d_pub_142 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pub_142 = erased
-- Once.LinCore.VCode.Emit.StraightPost._.Rel.Names.rdC
d_rdC_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rdC_146 ~v0 ~v1 = du_rdC_146
du_rdC_146 ::
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rdC_146 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.du_rdC_246 v1 v2 v3 v4
-- Once.LinCore.VCode.Emit.StraightPost._.FlatState
d_FlatState_152 a0 a1 = ()
-- Once.LinCore.VCode.Emit.StraightPost._.FlatState.falloc
d_falloc_162 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_falloc_162 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.FlatState.fclosure
d_fclosure_164 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_164 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.FlatState.flink
d_flink_166 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_166 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.FlatState.floc
d_floc_168 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_floc_168 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.FlatState.fpc
d_fpc_170 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_170 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.FlatState.fret
d_fret_172 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_172 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost._.readLoc
d_readLoc_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_readLoc_176 ~v0 ~v1 = du_readLoc_176
du_readLoc_176 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_readLoc_176
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1714
-- Once.LinCore.VCode.Emit.StraightPost._.writeLocToStack
d_writeLocToStack_178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_writeLocToStack_178 ~v0 v1 = du_writeLocToStack_178 v1
du_writeLocToStack_178 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_writeLocToStack_178 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLocToStack_1894
      (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost.okval
d_okval_198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  Bool ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_okval_198 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_okval_198 v3
du_okval_198 :: Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_okval_198 v0
  = coe
      seq (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
-- Once.LinCore.VCode.Emit.StraightPost.∧-t
d_'8743''45't_212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45't_212 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P._.Mem
d_Mem_230 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Emit.StraightPost.P._.Mem.alloc
d_alloc_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost.P._.Mem.loc
d_loc_240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost.P._.MemRel
d_MemRel_244 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Emit.StraightPost.P._.cur
d_cur_248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 -> AgdaAny
d_cur_248 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_cur_248
du_cur_248 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 -> AgdaAny
du_cur_248
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.du_cur_170
-- Once.LinCore.VCode.Emit.StraightPost.P._.MemRel.al-eq
d_al'45'eq_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_al'45'eq_252 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P._.MemRel.flt-eq
d_flt'45'eq_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flt'45'eq_254 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P._.MemRel.hlt-eq
d_hlt'45'eq_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hlt'45'eq_256 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P._.MemRel.lft-eq
d_lft'45'eq_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lft'45'eq_258 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P._.MemRel.log-eq
d_log'45'eq_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_log'45'eq_260 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P._.MemRel.pub
d_pub_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pub_262 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P._.Names.rdC
d_rdC_266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rdC_266 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_rdC_266
du_rdC_266 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rdC_266
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.du_rdC_246
-- Once.LinCore.VCode.Emit.StraightPost.P._.rdC
d_rdC_272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rdC_272 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 = du_rdC_272 v3 v5
du_rdC_272 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rdC_272 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.du_rdC_246 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Emit.StraightPost.P.gpN
d_gpN_276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer -> (Integer -> Integer) -> Integer
d_gpN_276 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_gpN_276 v1
du_gpN_276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> Integer
du_gpN_276 v0
  = coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'gp_146 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost.P.Post
d_Post_288 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
data T_Post_288 = C_constructor_320
-- Once.LinCore.VCode.Emit.StraightPost.P.Post.rel
d_rel_310 ::
  T_Post_288 -> MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180
d_rel_310 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.Post.at-d
d_at'45'd_312 ::
  T_Post_288 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at'45'd_312 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.Post.others
d_others_316 ::
  T_Post_288 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_others_316 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.Post.runs
d_runs_318 ::
  T_Post_288 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_runs_318 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.FitsC
d_FitsC_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> ()
d_FitsC_322 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.rd-regs
d_rd'45'regs_334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rd'45'regs_334 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.rel-regs
d_rel'45'regs_356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180
d_rel'45'regs_356 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.At.s₀
d_s'8320'_382 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_s'8320'_382 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_s'8320'_382 v1
du_s'8320'_382 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_s'8320'_382 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost.P.At.rg
d_rg_384 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128
d_rg_384 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_rg_384 v1
du_rg_384 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128
du_rg_384 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
-- Once.LinCore.VCode.Emit.StraightPost.P.At.al
d_al_386 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_al_386 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_al_386 v1
du_al_386 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
du_al_386 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.LinCore.VCode.Emit.StraightPost.P.At.cd
d_cd_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Integer
d_cd_388 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
  = du_cd_388 v6 v11
du_cd_388 :: (Integer -> Integer) -> Integer -> Integer
du_cd_388 v0 v1 = coe v0 v1
-- Once.LinCore.VCode.Emit.StraightPost.P.At.jd
d_jd_390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> Integer
d_jd_390 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
  = du_jd_390 v3 v5 v6 v11
du_jd_390 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
du_jd_390 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Slot.d_slot_24 (coe v0)
      (coe v1) (coe du_cd_388 (coe v2) (coe v3))
-- Once.LinCore.VCode.Emit.StraightPost.P.At.rel-keep
d_rel'45'keep_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180
d_rel'45'keep_396 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.At.rdC-eq
d_rdC'45'eq_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rdC'45'eq_420 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.At.postGpK
d_postGpK_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> T_Post_288
d_postGpK_432 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.At._.rk
d_rk_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128
d_rk_448 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 v13
         ~v14 ~v15 ~v16 ~v17
  = du_rk_448 v8 v13
du_rk_448 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Bool -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128
du_rk_448 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_rkill_1378 (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
-- Once.LinCore.VCode.Emit.StraightPost.P.At._.fG
d_fG_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_fG_450 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 ~v10 v11 ~v12 v13
         v14 ~v15 ~v16 v17
  = du_fG_450 v6 v8 v11 v13 v14 v17
du_fG_450 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_fG_450 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
            (coe du_rk_448 (coe v1) (coe v3))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60
               (coe du_cd_388 (coe v0) (coe v2)))
            v4)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v1))))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v1))
      (coe v5)
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v1))
-- Once.LinCore.VCode.Emit.StraightPost.P.At.postGp
d_postGp_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> T_Post_288
d_postGp_470 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.At.postSl
d_postSl_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> T_Post_288
d_postSl_478 = erased
-- Once.LinCore.VCode.Emit.StraightPost.P.At._.sB
d_sB_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_sB_498 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19
  = du_sB_498 v8 v13
du_sB_498 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_sB_498 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134 (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
-- Once.LinCore.VCode.Emit.StraightPost.P.At._.fS
d_fS_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_fS_500 ~v0 v1 ~v2 v3 ~v4 v5 v6 ~v7 v8 ~v9 ~v10 v11 ~v12 v13 ~v14
         ~v15 v16 ~v17 ~v18 v19
  = du_fS_500 v1 v3 v5 v6 v8 v11 v13 v16 v19
du_fS_500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_fS_500 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLocToStack_1894
         (coe v0) (coe du_sB_498 (coe v4) (coe v6))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.du_cur_170
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v4)))
         (coe du_jd_390 (coe v1) (coe v2) (coe v3) (coe v5)) (coe v7))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v4))
      (coe v8)
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v4))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v4))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v4))
-- Once.LinCore.VCode.Emit.StraightPost.P.At._.pub-write
d_pub'45'write_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Lit.T_MemRel_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pub'45'write_504 = erased
