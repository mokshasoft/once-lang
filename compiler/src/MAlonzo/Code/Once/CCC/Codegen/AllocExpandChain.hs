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

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandChain where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Membership.DecSetoid
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.All.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandFree
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep
import qualified MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Relation.Binary.PropositionalEquality.Properties
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.CCC.Codegen.AllocExpandChain._.FlatState
d_FlatState_12 a0 = ()
-- Once.CCC.Codegen.AllocExpandChain._.block-base?
d_block'45'base'63'_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 -> Bool
d_block'45'base'63'_16 ~v0 = du_block'45'base'63'_16
du_block'45'base'63'_16 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 -> Bool
du_block'45'base'63'_16
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_block'45'base'63'_1044
-- Once.CCC.Codegen.AllocExpandChain._.fetch
d_fetch_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
d_fetch_18 ~v0 = du_fetch_18
du_fetch_18 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
du_fetch_18 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.AllocExpandChain._.flat-exec-instr
d_flat'45'exec'45'instr_20 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_20 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2508
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.straight-at
d_straight'45'at_22 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_straight'45'at_22 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_straight'45'at_1268 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.straight-go
d_straight'45'go_24 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_straight'45'go_24 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_straight'45'go_1262 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.FlatState.falloc
d_falloc_28 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
d_falloc_28 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.FlatState.fclosure
d_fclosure_30 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_30 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.FlatState.flink
d_flink_32 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_32 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.FlatState.floc
d_floc_34 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100
d_floc_34 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.FlatState.fpc
d_fpc_36 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_36 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.FlatState.fret
d_fret_38 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_38 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.FlatSteps
d_FlatSteps_42 a0 a1 a2 a3 a4 = ()
-- Once.CCC.Codegen.AllocExpandChain._.blk
d_blk_54 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_blk_54 ~v0 = du_blk_54
du_blk_54 ::
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_blk_54
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52
-- Once.CCC.Codegen.AllocExpandChain._.rec-loc
d_rec'45'loc_56 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
d_rec'45'loc_56 ~v0 = du_rec'45'loc_56
du_rec'45'loc_56 ::
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
du_rec'45'loc_56
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
-- Once.CCC.Codegen.AllocExpandChain._.ref-of
d_ref'45'of_58 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
d_ref'45'of_58 ~v0 = du_ref'45'of_58
du_ref'45'of_58 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
du_ref'45'of_58
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_ref'45'of_10
-- Once.CCC.Codegen.AllocExpandChain._.Chain
d_Chain_184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_Chain_184 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel
d_Rel_188 a0 a1 a2 a3 a4 a5 = ()
-- Once.CCC.Codegen.AllocExpandChain._.Rel.lists
d_lists_196 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> [Integer]
d_lists_196 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-below
d_r'45'below_198 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r'45'below_198 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-clo
d_r'45'clo_200 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'clo_200 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-csize
d_r'45'csize_202 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'csize_202 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'csize_436
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-frame
d_r'45'frame_204 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'frame_204 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-heads
d_r'45'heads_206 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r'45'heads_206 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'heads_390
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-inj
d_r'45'inj_208 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'inj_208 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-lbelow
d_r'45'lbelow_210 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lbelow_210 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lbelow_402
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-link
d_r'45'link_212 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'link_212 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-loc
d_r'45'loc_214 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394
d_r'45'loc_214 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'loc_366
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-lone
d_r'45'lone_216 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'lone_216 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-lpos
d_r'45'lpos_218 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lpos_218 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lpos_396
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-lsize
d_r'45'lsize_220 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lsize_220 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lsize_444
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-luniq
d_r'45'luniq_222 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_r'45'luniq_222 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'luniq_406
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-marks
d_r'45'marks_224 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'marks_224 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-next
d_r'45'next_226 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'next_226 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'next_416
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-next-slot
d_r'45'next'45'slot_228 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'next'45'slot_228 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-nofree
d_r'45'nofree_230 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'nofree_230 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-not-free
d_r'45'not'45'free_232 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_r'45'not'45'free_232 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-pc
d_r'45'pc_234 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'pc_234 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-pfresh
d_r'45'pfresh_236 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'pfresh_236 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-pnext
d_r'45'pnext_238 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'pnext_238 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'pnext_418
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-rec0
d_r'45'rec0_240 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'rec0_240 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-ret
d_r'45'ret_242 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'ret_242 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-saved
d_r'45'saved_244 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'saved_244 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-size
d_r'45'size_246 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'size_246 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'size_372
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-slots
d_r'45'slots_248 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'slots_248 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-unsized
d_r'45'unsized_250 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'unsized_250 = erased
-- Once.CCC.Codegen.AllocExpandChain._.Rel.r-ρbelow
d_r'45'ρbelow_252 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'ρbelow_252 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'ρbelow_426
      (coe v0)
-- Once.CCC.Codegen.AllocExpandChain._.Rel.ρ
d_ρ_254 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> Integer
d_ρ_254 v0
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain.AE.baseOk
d_baseOk_384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 -> Bool
d_baseOk_384 ~v0 = du_baseOk_384
du_baseOk_384 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 -> Bool
du_baseOk_384
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_baseOk_5564
-- Once.CCC.Codegen.AllocExpandChain.AE.chainFree
d_chainFree_420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainFree_420 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_chainFree_5624 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain.AE.chainStep
d_chainStep_424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainStep_424 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_chainStep_5626 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain.AE.freeMem
d_freeMem_474 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_freeMem_474 ~v0 = du_freeMem_474
du_freeMem_474 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_freeMem_474
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_freeMem_5348
-- Once.CCC.Codegen.AllocExpandChain.AE.linkOf
d_linkOf_494 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_linkOf_494 ~v0 = du_linkOf_494
du_linkOf_494 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_linkOf_494
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_linkOf_5604
-- Once.CCC.Codegen.AllocExpandChain.≡ᵇ-refl
d_'8801''7495''45'refl_660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_660 = erased
-- Once.CCC.Codegen.AllocExpandChain.≡ᵇ-miss
d_'8801''7495''45'miss_668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'miss_668 = erased
-- Once.CCC.Codegen.AllocExpandChain.≡ᵇ-t
d_'8801''7495''45't_692 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45't_692 = erased
-- Once.CCC.Codegen.AllocExpandChain.inv3
d_inv3_726 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inv3_726 ~v0 v1 v2 v3 ~v4 = du_inv3_726 v1 v2 v3
du_inv3_726 ::
  Bool -> Bool -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inv3_726 v0 v1 v2
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe
            seq (coe v2)
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
               (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))))
-- Once.CCC.Codegen.AllocExpandChain.not-t
d_not'45't_730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45't_730 = erased
-- Once.CCC.Codegen.AllocExpandChain.split∨
d_split'8744'_736 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_split'8744'_736 ~v0 v1 v2 ~v3 = du_split'8744'_736 v1 v2
du_split'8744'_736 ::
  Bool -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_split'8744'_736 v0 v1
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
-- Once.CCC.Codegen.AllocExpandChain.t≢f
d_t'8802'f_738 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'f_738 = erased
-- Once.CCC.Codegen.AllocExpandChain.nothing≢just
d_nothing'8802'just_744 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_nothing'8802'just_744 = erased
-- Once.CCC.Codegen.AllocExpandChain.free-hit
d_free'45'hit_752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_free'45'hit_752 = erased
-- Once.CCC.Codegen.AllocExpandChain._.go
d_go_768 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_768 = erased
-- Once.CCC.Codegen.AllocExpandChain.free-miss
d_free'45'miss_778 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_free'45'miss_778 = erased
-- Once.CCC.Codegen.AllocExpandChain.Lnk
d_Lnk_788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer -> [Integer] -> Integer -> ()
d_Lnk_788 = erased
-- Once.CCC.Codegen.AllocExpandChain.lnk-last
d_lnk'45'last_814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  [Integer] ->
  Integer ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_lnk'45'last_814 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_lnk'45'last_814 v3 v5
du_lnk'45'last_814 ::
  [Integer] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_lnk'45'last_814 v0 v1
  = case coe v0 of
      []
        -> coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased
      (:) v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54
                    (coe du_lnk'45'last_814 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.lnk-frame
d_lnk'45'frame_846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  [Integer] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  AgdaAny -> AgdaAny
d_lnk'45'frame_846 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7
  = du_lnk'45'frame_846 v4 v7
du_lnk'45'frame_846 :: [Integer] -> AgdaAny -> AgdaAny
du_lnk'45'frame_846 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                    (coe du_lnk'45'frame_846 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked
d_Walked_894 a0 a1 a2 a3 a4 a5 a6 = ()
data T_Walked_894
  = C_constructor_988 Integer [Integer] AgdaAny
                      MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
                      (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
                       Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                      (Integer -> Bool)
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-b
d_w'45'b_948 :: T_Walked_894 -> Integer
d_w'45'b_948 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-bs
d_w'45'bs_950 :: T_Walked_894 -> [Integer]
d_w'45'bs_950 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-v
d_w'45'v_952 ::
  T_Walked_894 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'v_952 = erased
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-lnk
d_w'45'lnk_954 :: T_Walked_894 -> AgdaAny
d_w'45'lnk_954 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-base
d_w'45'base_958 ::
  T_Walked_894 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_w'45'base_958 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-pos
d_w'45'pos_960 ::
  T_Walked_894 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_w'45'pos_960 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-uniq
d_w'45'uniq_962 ::
  T_Walked_894 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_w'45'uniq_962 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-H
d_w'45'H_964 ::
  T_Walked_894 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_w'45'H_964 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-st
d_w'45'st_966 ::
  T_Walked_894 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'st_966 = erased
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-hit
d_w'45'hit_970 ::
  T_Walked_894 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'hit_970 = erased
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-miss
d_w'45'miss_974 ::
  T_Walked_894 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'miss_974 = erased
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-M
d_w'45'M_976 :: T_Walked_894 -> Integer -> Bool
d_w'45'M_976 v0
  = case coe v0 of
      C_constructor_988 v1 v2 v4 v5 v6 v7 v8 v12 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-al
d_w'45'al_978 ::
  T_Walked_894 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'al_978 = erased
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-mhit
d_w'45'mhit_982 ::
  T_Walked_894 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'mhit_982 = erased
-- Once.CCC.Codegen.AllocExpandChain.Walked.w-mmiss
d_w'45'mmiss_986 ::
  T_Walked_894 ->
  Integer ->
  (MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'mmiss_986 = erased
-- Once.CCC.Codegen.AllocExpandChain.walk
d_walk_1002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Walked_894
d_walk_1002 v0 v1 v2 v3 v4 v5 v6 ~v7
  = du_walk_1002 v0 v1 v2 v3 v4 v5 v6
du_walk_1002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  T_Walked_894
du_walk_1002 v0 v1 v2 v3 v4 v5 v6
  = let v7 = subInt (coe v2) (coe (1 :: Integer)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v8
           -> case coe v8 of
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v9
                  -> case coe v9 of
                       MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48 v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14 v12
                                -> coe
                                     du_walk'45'g_1022 v0 v1 v7 v12 v4 v5 v6
                                     (coe
                                        MAlonzo.Code.Once.CCC.Machine.SMCore.du_baseOk_5564 (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52
                                           (coe v12))
                                        (coe v6))
                                     (eqInt (coe v12) (coe v4)) erased
                                     (coe
                                        MAlonzo.Code.Once.CCC.Machine.SMCore.du_linkOf_5604
                                        (coe
                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                                              (coe
                                                 MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
                                                 (coe v10) (coe (0 :: Integer)))))
                                        (coe v5))
                                     erased erased
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Codegen.AllocExpandChain.walk-g
d_walk'45'g_1022 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Walked_894
d_walk'45'g_1022 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9
  = du_walk'45'g_1022 v0 v1 v2 v3 v4 v5 v6 v7 v9
du_walk'45'g_1022 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Walked_894
du_walk'45'g_1022 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v7
      then if coe v8
             then coe
                    (\ v9 v10 v11 v12 ->
                       coe
                         C_constructor_988 v3
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) erased
                         (coe
                            MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
                            (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
                         (coe du_pos_1172)
                         (coe
                            MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28
                            (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                            (coe
                               MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C_'91''93'_22))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.du_freeMem_5348
                            (coe
                               MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52 (coe v3))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124 (coe v5)))
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.du_freeMark_5354
                            (coe
                               MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52 (coe v3))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1634 (coe v6))))
             else coe
                    (\ v9 v10 ->
                       case coe v10 of
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                           -> coe
                                (\ v12 v13 ->
                                   coe
                                     C_constructor_988 v3
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                        (coe
                                           d_w'45'b_948
                                           (coe
                                              du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                              (coe v5) (coe v6) (coe v11)))
                                        (coe
                                           d_w'45'bs_950
                                           (coe
                                              du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                              (coe v5) (coe v6) (coe v11))))
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                        (coe
                                           du_lnk'45'frame_846
                                           (coe
                                              d_w'45'bs_950
                                              (coe
                                                 du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v11)))
                                           (coe
                                              d_w'45'lnk_954
                                              (coe
                                                 du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v11)))))
                                     (coe
                                        MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                           erased)
                                        (coe
                                           MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
                                           (coe
                                              (\ v14 v15 ->
                                                 case coe v15 of
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v16 v17
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                          (coe v16)
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                             (coe
                                                                du_split'8744'_736
                                                                (coe eqInt (coe v14) (coe v3))
                                                                (coe
                                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1634
                                                                   v6 v14)))
                                                   _ -> MAlonzo.RTE.mazUnreachableError))
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 d_w'45'b_948
                                                 (coe
                                                    du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3)
                                                    (coe v4) (coe v5) (coe v6) (coe v11)))
                                              (coe
                                                 d_w'45'bs_950
                                                 (coe
                                                    du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3)
                                                    (coe v4) (coe v5) (coe v6) (coe v11))))
                                           (coe
                                              d_w'45'base_958
                                              (coe
                                                 du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3)
                                                 (coe v4) (coe v5) (coe v6) (coe v11)))))
                                     (coe du_pos_1236)
                                     (coe
                                        MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28
                                        (coe
                                           MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 d_w'45'b_948
                                                 (coe
                                                    du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3)
                                                    (coe v4) (coe v5) (coe v6) (coe v11)))
                                              (coe
                                                 d_w'45'bs_950
                                                 (coe
                                                    du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3)
                                                    (coe v4) (coe v5) (coe v6) (coe v11))))
                                           erased)
                                        (d_w'45'uniq_962
                                           (coe
                                              du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                              (coe v5) (coe v6) (coe v11))))
                                     (d_w'45'H_964
                                        (coe
                                           du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v11)))
                                     (d_w'45'M_976
                                        (coe
                                           du_W_1248 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                           (coe v5) (coe v6) (coe v11))))
                         MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           -> coe (\ v11 v12 -> MAlonzo.RTE.mazUnreachableError)
                         _ -> MAlonzo.RTE.mazUnreachableError)
      else coe (\ v9 v10 v11 v12 -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Codegen.AllocExpandChain._.i
d_i_1168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_i_1168 ~v0 v1 ~v2 v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_i_1168 v1 v3 v6
du_i_1168 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_i_1168 v0 v1 v2
  = coe
      du_inv3_726
      (coe
         eqInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1632 v2 v1)
         (coe v0))
      (coe ltInt (coe (0 :: Integer)) (coe v0))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1634 v2 v1))
-- Once.CCC.Codegen.AllocExpandChain._.sz
d_sz_1170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sz_1170 = erased
-- Once.CCC.Codegen.AllocExpandChain._.pos
d_pos_1172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_pos_1172 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_pos_1172
du_pos_1172 :: MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_pos_1172
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
      (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpandChain._.fr
d_fr_1178 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fr_1178 = erased
-- Once.CCC.Codegen.AllocExpandChain._.i
d_i_1232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_i_1232 ~v0 v1 ~v2 v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_i_1232 v1 v3 v6
du_i_1232 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_i_1232 v0 v1 v2
  = coe
      du_inv3_726
      (coe
         eqInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1632 v2 v1)
         (coe v0))
      (coe ltInt (coe (0 :: Integer)) (coe v0))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1634 v2 v1))
-- Once.CCC.Codegen.AllocExpandChain._.sz
d_sz_1234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sz_1234 = erased
-- Once.CCC.Codegen.AllocExpandChain._.pos
d_pos_1236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_pos_1236 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_pos_1236
du_pos_1236 :: MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_pos_1236
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
      (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpandChain._.fr
d_fr_1242 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fr_1242 = erased
-- Once.CCC.Codegen.AllocExpandChain._.s₁
d_s'8321'_1244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100
d_s'8321'_1244 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_s'8321'_1244 v3 v5 v6
du_s'8321'_1244 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100
du_s'8321'_1244 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_freeBlock_5540
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52 (coe v0))
         (coe v1) (coe v2))
-- Once.CCC.Codegen.AllocExpandChain._.al₁
d_al'8321'_1246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
d_al'8321'_1246 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_al'8321'_1246 v3 v5 v6
du_al'8321'_1246 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
du_al'8321'_1246 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_freeBlock_5540
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52 (coe v0))
         (coe v1) (coe v2))
-- Once.CCC.Codegen.AllocExpandChain._.W
d_W_1248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Walked_894
d_W_1248 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8 v9 ~v10 ~v11
  = du_W_1248 v0 v1 v2 v3 v4 v5 v6 v9
du_W_1248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Walked_894
du_W_1248 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_walk_1002 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4)
      (coe du_s'8321'_1244 (coe v3) (coe v5) (coe v6))
      (coe du_al'8321'_1246 (coe v3) (coe v5) (coe v6))
-- Once.CCC.Codegen.AllocExpandChain._.notb
d_notb_1252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_notb_1252 = erased
-- Once.CCC.Codegen.AllocExpandChain._..extendedlambda1
d_'46'extendedlambda1_1276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'46'extendedlambda1_1276 = erased
-- Once.CCC.Codegen.AllocExpandChain._..extendedlambda2
d_'46'extendedlambda2_1296 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'46'extendedlambda2_1296 = erased
-- Once.CCC.Codegen.AllocExpandChain.Run.O
d_O_1356 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_O_1356 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18
  = du_O_1356 v2 v7
du_O_1356 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_O_1356 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe v1)
-- Once.CCC.Codegen.AllocExpandChain.Run.x₁
d_x'8321'_1358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8321'_1358 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17 ~v18
  = du_x'8321'_1358 v2 v4 v6
du_x'8321'_1358 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8321'_1358 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1906
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
            (coe MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14 (coe v1))
            (coe (0 :: Integer)))
         (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0))
-- Once.CCC.Codegen.AllocExpandChain.Run.x₂
d_x'8322'_1360 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8322'_1360 ~v0 ~v1 v2 v3 v4 ~v5 v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17 ~v18
  = du_x'8322'_1360 v2 v3 v4 v6 v7
du_x'8322'_1360 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8322'_1360 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1906
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
            (coe du_x'8321'_1358 (coe v0) (coe v2) (coe v3)))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
            (coe v1))
         (coe du_O_1356 (coe v0) (coe v4)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136
         (coe du_x'8321'_1358 (coe v0) (coe v2) (coe v3)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138
            (coe du_x'8321'_1358 (coe v0) (coe v2) (coe v3))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140
         (coe du_x'8321'_1358 (coe v0) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142
         (coe du_x'8321'_1358 (coe v0) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144
         (coe du_x'8321'_1358 (coe v0) (coe v2) (coe v3)))
-- Once.CCC.Codegen.AllocExpandChain.Run.blk≢rec
d_blk'8802'rec_1364 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_blk'8802'rec_1364 = erased
-- Once.CCC.Codegen.AllocExpandChain.Run.run
d_run_1372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run_1372 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
           ~v14 ~v15 ~v16 ~v17 ~v18
  = du_run_1372 v3 v7 v8
du_run_1372 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run_1372 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.du_FlatSteps'45''43''43'_1394
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'link_582
         (coe v2) (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'store'45'rec'45'r_520
         (coe v1) (coe v0))
-- Once.CCC.Codegen.AllocExpandChain.Run.out-head
d_out'45'head_1374 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'head_1374 = erased
-- Once.CCC.Codegen.AllocExpandChain.Run.out-link
d_out'45'link_1376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'link_1376 = erased
-- Once.CCC.Codegen.AllocExpandChain.Run.out-other
d_out'45'other_1382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'other_1382 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step.E
d_E_1426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_E_1426 ~v0 v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 = du_E_1426 v1 v2
du_E_1426 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_E_1426 v0 v1
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_256 v0 v1
-- Once.CCC.Codegen.AllocExpandChain.Step.succ-of
d_succ'45'of_1434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_succ'45'of_1434 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10
  = du_succ'45'of_1434 v9
du_succ'45'of_1434 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_succ'45'of_1434 v0
  = let v1 = subInt (coe v0) (coe (1 :: Integer)) in
    coe
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
-- Once.CCC.Codegen.AllocExpandChain.Step.sized-live
d_sized'45'live_1448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sized'45'live_1448 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10
                     ~v11 v12 ~v13 ~v14 v15
  = du_sized'45'live_1448 v8 v12 v15
du_sized'45'live_1448 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sized'45'live_1448 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_pos_1468 (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe du_below_1488 (coe v0) (coe v1)) (coe v2))
-- Once.CCC.Codegen.AllocExpandChain.Step._.pos
d_pos_1468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_pos_1468 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
           ~v13 ~v14 ~v15
  = du_pos_1468 v12
du_pos_1468 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_pos_1468 v0 = coe du_nz_1476 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.nz
d_nz_1476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_nz_1476 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 v16 ~v17
  = du_nz_1476 v16
du_nz_1476 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_nz_1476 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      _ -> coe
             MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
             (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
-- Once.CCC.Codegen.AllocExpandChain.Step._.below
d_below_1488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_below_1488 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 v12
             ~v13 ~v14 ~v15
  = du_below_1488 v8 v12
du_below_1488 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_below_1488 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8816''8658''62'_3032
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1630
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)))
      (coe v1)
-- Once.CCC.Codegen.AllocExpandChain.Step.push-all
d_push'45'all_1498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  [Integer] -> [Integer] -> [Integer]
d_push'45'all_1498 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
                   v12
  = du_push'45'all_1498 v10 v11 v12
du_push'45'all_1498 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  [Integer] -> [Integer] -> [Integer]
du_push'45'all_1498 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2))
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step.push-mem
d_push'45'mem_1520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_push'45'mem_1520 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
                   v12 ~v13 v14
  = du_push'45'mem_1520 v10 v11 v12 v14
du_push'45'mem_1520 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_push'45'mem_1520 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then case coe v5 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v6
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.du_map_84
                           (\ v7 ->
                              coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v7))
                           (\ v7 -> v7)
                           (coe
                              MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8315'_206
                              v1 v2 v3)
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v5)
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step.step-chain
d_step'45'chain_1558 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step'45'chain_1558 v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 v12
                     v13 ~v14 ~v15 ~v16
  = du_step'45'chain_1558 v0 v1 v6 v8 v9 v10 v11 v12 v13
du_step'45'chain_1558 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step'45'chain_1558 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_go_1602 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8)
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_block'45'base'63'_1044
         (coe v6)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
               (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v3)))
            (coe v7))
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_block'45'base'63'_1044
         (coe v6)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
               (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v3)))
            (coe v8))
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1278 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v3))
         (coe v7))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regRd_1278 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v3))
         (coe v8))
-- Once.CCC.Codegen.AllocExpandChain.Step._.∧-r
d_'8743''45'r_1586 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_1586 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._.go
d_go_1602 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1602 v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 v12 v13 ~v14
          ~v15 ~v16 v17 v18 v19 v20 ~v21 ~v22 ~v23 ~v24
  = du_go_1602 v0 v1 v6 v8 v9 v10 v11 v12 v13 v17 v18 v19 v20
du_go_1602 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  Bool -> Bool -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1602 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      seq (coe v9)
      (coe
         seq (coe v10)
         (coe
            seq (coe v11)
            (coe
               seq (coe v12)
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_x'8322'_1360 (coe v4) (coe du_h_1678 (coe v1) (coe v6))
                     (coe
                        MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v5
                        (coe du_t_1642 (coe v3) (coe v8)))
                     (coe du_v'8320'_1710 (coe v1) (coe v2) (coe v5) (coe v6)) (coe v7))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe
                        du_run_1372 (coe du_h_1678 (coe v1) (coe v6)) (coe v7) (coe v8))
                     (coe
                        du_R'8242'_2034 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                        (coe v6) (coe v7) (coe v8)))))))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.s
d_s_1628 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100
d_s_1628 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_s_1628 v8
du_s_1628 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100
du_s_1628 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.al
d_al_1630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
d_al_1630 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_al_1630 v8
du_al_1630 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
du_al_1630 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.pc
d_pc_1632 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_pc_1632 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_pc_1632 v8
du_pc_1632 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
du_pc_1632 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.O
d_O_1634 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_O_1634 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_O_1634 v8 v12
du_O_1634 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_O_1634 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
         (coe du_s_1628 (coe v0)))
      (coe v1)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.I
d_I_1636 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_I_1636 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_I_1636 v8 v13
du_I_1636 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_I_1636 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
         (coe du_s_1628 (coe v0)))
      (coe v1)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.N
d_N_1638 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_N_1638 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_N_1638 v8
du_N_1638 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
du_N_1638 v0
  = coe
      addInt (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1630
         (coe du_al_1630 (coe v0)))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.BI
d_BI_1640 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandFree.T_Base_192
d_BI_1640 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 v13
          ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_BI_1640 v8 v13
du_BI_1640 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandFree.T_Base_192
du_BI_1640 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandFree.du_base'45'of_228
      (coe du_I_1636 (coe v0) (coe v1)) erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.t
d_t_1642 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_t_1642 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_t_1642 v8 v13
du_t_1642 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Integer
du_t_1642 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandFree.d_b'45'ref_210
      (coe du_BI_1640 (coe v0) (coe v1))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.nfw
d_nfw_1644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nfw_1644 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.W
d_W_1648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Walked_894
d_W_1648 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12 v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_W_1648 v0 v8 v11 v12 v13
du_W_1648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_Walked_894
du_W_1648 v0 v1 v2 v3 v4
  = coe
      du_walk_1002 (coe v0) (coe v2) (coe du_N_1638 (coe v1))
      (coe du_O_1634 (coe v1) (coe v3)) (coe du_t_1642 (coe v1) (coe v4))
      (coe du_s_1628 (coe v1)) (coe du_al_1630 (coe v1))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.B
d_B_1650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> [Integer]
d_B_1650 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12 v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_B_1650 v0 v8 v11 v12 v13
du_B_1650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> [Integer]
du_B_1650 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         d_w'45'b_948
         (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
      (coe
         d_w'45'bs_950
         (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.H
d_H_1652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_H_1652 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12 v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_H_1652 v0 v8 v11 v12 v13
du_H_1652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_H_1652 v0 v1 v2 v3 v4
  = coe
      d_w'45'H_964
      (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.M
d_M_1654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer -> Bool
d_M_1654 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12 v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_M_1654 v0 v8 v11 v12 v13
du_M_1654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> Bool
du_M_1654 v0 v1 v2 v3 v4
  = coe
      d_w'45'M_976
      (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.fs″
d_fs'8243'_1656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_fs'8243'_1656 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12
                v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_fs'8243'_1656 v0 v8 v11 v12 v13
du_fs'8243'_1656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_fs'8243'_1656 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1136
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
            (coe du_s_1628 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1122
            (coe du_s_1628 (coe v1)))
         (coe du_H_1652 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1126
            (coe du_s_1628 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1128
            (coe du_s_1628 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1130
            (coe du_s_1628 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1132
            (coe du_s_1628 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1134
            (coe du_s_1628 (coe v1))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1638
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1622
            (coe du_al_1630 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1624
            (coe du_al_1630 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1626
            (coe du_al_1630 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'slot_1628
            (coe du_al_1630 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1630
            (coe du_al_1630 (coe v1)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1632
            (coe du_al_1630 (coe v1)))
         (coe du_M_1654 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_marks_1636
            (coe du_al_1630 (coe v1))))
      (coe addInt (coe (1 :: Integer)) (coe du_pc_1632 (coe v1)))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v1))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.eq
d_eq_1658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eq_1658 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.inB-live
d_inB'45'live_1666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inB'45'live_1666 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11
                   ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 ~v22
  = du_inB'45'live_1666 v8 v21
du_inB'45'live_1666 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inB'45'live_1666 v0 v1
  = coe du_sized'45'live_1448 (coe v0) (coe v1) erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.tB
d_tB_1672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tB_1672 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12 v13
          ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_tB_1672 v0 v8 v11 v12 v13
du_tB_1672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_tB_1672 v0 v1 v2 v3 v4
  = coe
      du_lnk'45'last_814
      (coe
         d_w'45'bs_950
         (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
      (coe
         d_w'45'lnk_954
         (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.lt
d_lt_1674 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lt_1674 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 v13
          ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_lt_1674 v8 v13
du_lt_1674 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lt_1674 v0 v1
  = coe
      du_inB'45'live_1666 (coe v0) (coe du_t_1642 (coe v0) (coe v1))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.c₀
d_c'8320'_1676 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_c'8320'_1676 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_c'8320'_1676 v1 v11
du_c'8320'_1676 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> Integer
du_c'8320'_1676 v0 v1
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_cls_18 v0 v1
-- Once.CCC.Codegen.AllocExpandChain.Step._._.h
d_h_1678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_h_1678 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_h_1678 v1 v11
du_h_1678 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> Integer
du_h_1678 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_head'45'word_28
      (coe du_c'8320'_1676 (coe v0) (coe v1))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.fe
d_fe_1684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_1684 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.f0
d_f0_1696 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f0_1696 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.f1
d_f1_1698 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f1_1698 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.hg
d_hg_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hg_1700 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.rb
d_rb_1702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rb_1702 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 ~v11 ~v12 v13
          ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_rb_1702 v8 v10 v13
du_rb_1702 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rb_1702 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376 v1
      (coe du_t_1642 (coe v0) (coe v2))
      (coe du_lt_1674 (coe v0) (coe v2))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.n
d_n_1704 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_n_1704 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_n_1704 v9
du_n_1704 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
du_n_1704 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         du_succ'45'of_1434
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1630
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0))))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.nx
d_nx_1706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nx_1706 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.hds
d_hds_1708 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hds_1708 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 v10 v11 ~v12 ~v13
           ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_hds_1708 v1 v6 v10 v11
du_hds_1708 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hds_1708 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'heads_390 v2
      (coe du_c'8320'_1676 (coe v0) (coe v3)) (coe v1 v3)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.v₀
d_v'8320'_1710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_v'8320'_1710 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_v'8320'_1710 v1 v6 v10 v11
du_v'8320'_1710 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_v'8320'_1710 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe du_hds_1708 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.hd
d_hd_1712 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd_1712 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.okf
d_okf_1714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_okf_1714 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.okl
d_okl_1716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_okl_1716 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.inx
d_inx_1718 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inx_1718 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.oeq
d_oeq_1720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_oeq_1720 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.oog
d_oog_1722 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_oog_1722 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.iog
d_iog_1726 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_iog_1726 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.b≢0
d_b'8802'0_1730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_b'8802'0_1730 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.ib
d_ib_1734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ib_1734 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.k>0
d_k'62'0_1740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_k'62'0_1740 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12
              v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_k'62'0_1740 v0 v8 v11 v12 v13
du_k'62'0_1740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_k'62'0_1740 v0 v1 v2 v3 v4
  = coe
      d_w'45'pos_960
      (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.of-T
d_of'45'T_1744 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_of'45'T_1744 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.RR.O
d_O_1754 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_O_1754 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_O_1754 v9 v12
du_O_1754 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_O_1754 v0 v1 = coe du_O_1356 (coe v0) (coe v1)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.RR.out-head
d_out'45'head_1756 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'head_1756 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.RR.out-link
d_out'45'link_1758 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'link_1758 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.RR.out-other
d_out'45'other_1760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'other_1760 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.RR.run
d_run_1762 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run_1762 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13
           ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_run_1762 v1 v11 v12 v13
du_run_1762 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run_1762 v0 v1 v2 v3
  = coe
      du_run_1372 (coe du_h_1678 (coe v0) (coe v1)) (coe v2) (coe v3)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.RR.x₁
d_x'8321'_1764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8321'_1764 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12 v13
               ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8321'_1764 v1 v6 v8 v9 v10 v11 v13
du_x'8321'_1764 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8321'_1764 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_x'8321'_1358 (coe v3)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_t_1642 (coe v2) (coe v6)))
      (coe du_v'8320'_1710 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.CCC.Codegen.AllocExpandChain.Step._._.RR.x₂
d_x'8322'_1766 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8322'_1766 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 v12 v13
               ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8322'_1766 v1 v6 v8 v9 v10 v11 v12 v13
du_x'8322'_1766 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8322'_1766 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_x'8322'_1360 (coe v3) (coe du_h_1678 (coe v0) (coe v5))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_t_1642 (coe v2) (coe v7)))
      (coe du_v'8320'_1710 (coe v0) (coe v1) (coe v4) (coe v5)) (coe v6)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.G
d_G_1768 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_G_1768 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 v12 v13 ~v14
         ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_G_1768 v1 v6 v8 v9 v10 v11 v12 v13
du_G_1768 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_G_1768 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_x'8322'_1360 (coe v3) (coe du_h_1678 (coe v0) (coe v5))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_t_1642 (coe v2) (coe v7)))
      (coe du_v'8320'_1710 (coe v0) (coe v1) (coe v4) (coe v5)) (coe v6)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.to′
d_to'8242'_1772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_to'8242'_1772 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22
  = du_to'8242'_1772 v22
du_to'8242'_1772 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_to'8242'_1772 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased))
                    erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.nm
d_nm_1786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_nm_1786 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.fro′
d_fro'8242'_1792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fro'8242'_1792 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22 ~v23
  = du_fro'8242'_1792 v22
du_fro'8242'_1792 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fro'8242'_1792 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._.inj′
d_inj'8242'_1808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inj'8242'_1808 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.ρ≢t
d_ρ'8802't_1820 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_ρ'8802't_1820 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.ref≢
d_ref'8802'_1836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_ref'8802'_1836 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.blk≢
d_blk'8802'_1848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_blk'8802'_1848 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.kept
d_kept_1858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kept_1858 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.inmap
d_inmap_1870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inmap_1870 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12 v13
             ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22
  = du_inmap_1870 v0 v8 v11 v12 v13 v22
du_inmap_1870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inmap_1870 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45'map'8315'_168
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            d_w'45'b_948
            (coe du_W_1648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
         (coe
            d_w'45'bs_950
            (coe
               du_walk_1002 (coe v0) (coe v2)
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1630
                     (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v1))))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
                  (coe
                     MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
                     (coe du_s_1628 (coe v1)))
                  (coe v3))
               (coe du_t_1642 (coe v1) (coe v4)) (coe du_s_1628 (coe v1))
               (coe du_al_1630 (coe v1)))))
      v5
-- Once.CCC.Codegen.AllocExpandChain.Step._._.lists′
d_lists'8242'_1876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [Integer]
d_lists'8242'_1876 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
                   v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_lists'8242'_1876 v0 v1 v8 v10 v11 v12 v13 v21
du_lists'8242'_1876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> [Integer]
du_lists'8242'_1876 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_push'45'all_1498
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v7)
         (coe du_c'8320'_1676 (coe v1) (coe v4)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v3))
         (coe du_B_1650 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6)))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v3 v7)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.chain-kept
d_chain'45'kept_1884 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny -> AgdaAny
d_chain'45'kept_1884 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
                     ~v11 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 ~v22 v23
  = du_chain'45'kept_1884 v10 v21 v23
du_chain'45'kept_1884 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> AgdaAny -> AgdaAny
du_chain'45'kept_1884 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.du_chain'45'frame_174
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v0 v1)
      (coe v2)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.seg
d_seg_1904 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [Integer] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_seg_1904 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 v10 v11 ~v12 ~v13
           ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22 v23 v24 ~v25
  = du_seg_1904 v1 v6 v10 v11 v22 v23 v24
du_seg_1904 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  [Integer] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_seg_1904 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe du_v'8320'_1710 (coe v0) (coe v1) (coe v2) (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                   (coe
                      du_chain'45'kept_1884 (coe v2)
                      (coe du_c'8320'_1676 (coe v0) (coe v3))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe du_hds_1708 (coe v0) (coe v1) (coe v2) (coe v3)))))))
      (:) v7 v8
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> case coe v6 of
                    MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28 v13 v14
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52
                                 (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v2 v7))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                 (coe
                                    du_seg_1904 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                                    (coe v10) (coe v14))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.ly
d_ly_1932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ly_1932 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 ~v22 ~v23 ~v24 ~v25
          ~v26 ~v27 ~v28
  = du_ly_1932 v8 v21
du_ly_1932 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ly_1932 v0 v1 = coe du_inB'45'live_1666 (coe v0) (coe v1)
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.y≢t
d_y'8802't_1934 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_y'8802't_1934 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.mid
d_mid_1936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mid_1936 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._.heads′
d_heads'8242'_1948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_heads'8242'_1948 v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12
                   v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22
  = du_heads'8242'_1948 v0 v1 v6 v8 v10 v11 v12 v13 v21 v22
du_heads'8242'_1948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_heads'8242'_1948 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_hd'8242'_1962 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v8)
         (coe du_c'8320'_1676 (coe v1) (coe v5)))
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.hd′
d_hd'8242'_1962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hd'8242'_1962 v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12 v13
                ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22 v23
  = du_hd'8242'_1962 v0 v1 v6 v8 v10 v11 v12 v13 v21 v22 v23
du_hd'8242'_1962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hd'8242'_1962 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v11 v12
        -> if coe v11
             then coe
                    seq (coe v12)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52
                          (coe
                             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
                             (d_w'45'b_948
                                (coe du_W_1648 (coe v0) (coe v3) (coe v5) (coe v6) (coe v7)))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                          (coe
                             du_seg_1904 (coe v1) (coe v2) (coe v4) (coe v5)
                             (coe
                                d_w'45'bs_950
                                (coe du_W_1648 (coe v0) (coe v3) (coe v5) (coe v6) (coe v7)))
                             (coe
                                d_w'45'lnk_954
                                (coe du_W_1648 (coe v0) (coe v3) (coe v5) (coe v6) (coe v7)))
                             (coe
                                d_w'45'uniq_962
                                (coe du_W_1648 (coe v0) (coe v3) (coe v5) (coe v6) (coe v7))))))
             else coe
                    seq (coe v12)
                    (coe
                       du_old_1984 (coe v4) (coe v8)
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'heads_390 v4 v8
                          v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._._.suc-inj
d_suc'45'inj_1978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_suc'45'inj_1978 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._._._.old
d_old_1984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_old_1984 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 ~v22 ~v23 v24
  = du_old_1984 v10 v21 v24
du_old_1984 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_old_1984 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                       (coe du_chain'45'kept_1884 (coe v0) (coe v1) (coe v6)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._.uniq
d_uniq_2000 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_uniq_2000 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 ~v12
            ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22 ~v23
  = du_uniq_2000 v1 v10 v11 v21 v22
du_uniq_2000 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
du_uniq_2000 v0 v1 v2 v3 v4
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'luniq_406 v1
             (coe du_c'8320'_1676 (coe v0) (coe v2))
      (:) v5 v6
        -> case coe v4 of
             MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28 v9 v10
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28
                    (coe
                       MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                       (coe
                          MAlonzo.Code.Data.List.Base.du_map_22
                          (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v1))
                          (coe v6))
                       (coe
                          MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_map'8314'_496
                          (coe v6)
                          (coe
                             MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266 v6
                             (\ v11 v12 v13 ->
                                coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436 v6 v9 v12
                                  erased)))
                       (coe
                          MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
                          (coe
                             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v1
                             (coe du_c'8320'_1676 (coe v0) (coe v2)))
                          erased))
                    (coe du_uniq_2000 (coe v0) (coe v1) (coe v2) (coe v6) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.ly
d_ly_2016 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ly_2016 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 ~v22 ~v23 ~v24 ~v25
  = du_ly_2016 v8 v21
du_ly_2016 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ly_2016 v0 v1 = coe du_inB'45'live_1666 (coe v0) (coe v1)
-- Once.CCC.Codegen.AllocExpandChain.Step._._.R′
d_R'8242'_2034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224
d_R'8242'_2034 v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 v12 v13
               ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_R'8242'_2034 v0 v1 v6 v8 v10 v11 v12 v13
du_R'8242'_2034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224
du_R'8242'_2034 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.C_constructor_450
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v4))
      (coe
         du_lists'8242'_1876 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.C_constructor_460
         (\ v8 v9 v10 ->
            coe
              du_live'8242'_2184 (coe v0) (coe v3) (coe v4) (coe v5) (coe v6)
              (coe v7) v8 v9))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'size_372
         (coe v4))
      (\ v8 v9 ->
         coe
           MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376 v4 v8
           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
              (coe du_to'8242'_1772 (coe v9))))
      (coe
         du_heads'8242'_1948 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6) (coe v7))
      (\ v8 v9 v10 ->
         coe
           du_lpos_2076 (coe v0) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
           (coe v8) (coe v9)
           (coe
              du_push'45'mem_1520
              (coe
                 MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v8)
                 (coe du_c'8320'_1676 (coe v1) (coe v5)))
              (coe
                 MAlonzo.Code.Data.List.Base.du_map_22
                 (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v4))
                 (coe du_B_1650 (coe v0) (coe v3) (coe v5) (coe v6) (coe v7)))
              (coe
                 MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v4 v8)
              (coe v10)))
      (\ v8 v9 v10 ->
         coe
           du_lbelow_2050 (coe v0) (coe v3) (coe v4) (coe v5) (coe v6)
           (coe v7) (coe v8) (coe v9)
           (coe
              du_push'45'mem_1520
              (coe
                 MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v8)
                 (coe du_c'8320'_1676 (coe v1) (coe v5)))
              (coe
                 MAlonzo.Code.Data.List.Base.du_map_22
                 (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v4))
                 (coe du_B_1650 (coe v0) (coe v3) (coe v5) (coe v6) (coe v7)))
              (coe
                 MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v4 v8)
              (coe v10)))
      (\ v8 ->
         coe
           du_luniq_2102 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5) (coe v6)
           (coe v7) (coe v8)
           (coe
              MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v8)
              (coe du_c'8320'_1676 (coe v1) (coe v5))))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'next_416
         (coe v4))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'pnext_418
         (coe v4))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'ρbelow_426
         (coe v4))
      (\ v8 v9 ->
         coe
           MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'csize_436 v4 v8
           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
              (coe du_to'8242'_1772 (coe v9))))
      (\ v8 v9 v10 v11 v12 v13 ->
         coe
           du_lsize_2246 (coe v0) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
           (coe v8) (coe v9)
           (coe
              du_push'45'mem_1520
              (coe
                 MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v8)
                 (coe du_c'8320'_1676 (coe v1) (coe v5)))
              (coe
                 MAlonzo.Code.Data.List.Base.du_map_22
                 (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v4))
                 (coe du_B_1650 (coe v0) (coe v3) (coe v5) (coe v6) (coe v7)))
              (coe
                 MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v4 v8)
              (coe v10))
           v11 v12)
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.Pm
d_Pm_2040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> Integer -> ()
d_Pm_2040 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.lbelow
d_lbelow_2050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lbelow_2050 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12 v13
              ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22 v23
  = du_lbelow_2050 v0 v8 v10 v11 v12 v13 v21 v22 v23
du_lbelow_2050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lbelow_2050 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                    (coe
                       MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376 v2
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_inmap_1870 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
                             (coe v11)))
                       (coe
                          du_inB'45'live_1666 (coe v1)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                du_inmap_1870 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
                                (coe v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
        -> coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lbelow_402 v2
             v6 v7 v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.lpos
d_lpos_2076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lpos_2076 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12 v13
            ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22 v23
  = du_lpos_2076 v0 v8 v10 v11 v12 v13 v21 v22 v23
du_lpos_2076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lpos_2076 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376 v2
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_inmap_1870 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
                             (coe v11)))
                       (coe
                          du_inB'45'live_1666 (coe v1)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                du_inmap_1870 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
                                (coe v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
        -> coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lpos_396 v2 v6
             v7 v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.luniq
d_luniq_2102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_luniq_2102 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12 v13
             ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22
  = du_luniq_2102 v0 v1 v8 v10 v11 v12 v13 v21 v22
du_luniq_2102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
du_luniq_2102 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v9 v10
        -> if coe v9
             then coe
                    seq (coe v10)
                    (coe
                       du_uniq_2000 (coe v1) (coe v3) (coe v4)
                       (coe du_B_1650 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6))
                       (coe
                          d_w'45'uniq_962
                          (coe du_W_1648 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6))))
             else coe
                    seq (coe v10)
                    (coe
                       MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'luniq_406 v3
                       v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.off-old
d_off'45'old_2116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_off'45'old_2116 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.lone
d_lone_2138 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lone_2138 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.live′
d_live'8242'_2184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_live'8242'_2184 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
                  v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22 ~v23
  = du_live'8242'_2184 v0 v8 v10 v11 v12 v13 v21 v22
du_live'8242'_2184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_live'8242'_2184 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_by_2196 (coe v2) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Data.List.Membership.DecSetoid.du__'8712''63'__60
         (coe
            MAlonzo.Code.Relation.Binary.PropositionalEquality.Properties.du_decSetoid_406
            (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_ref'45'of_10
            (coe v6))
         (coe du_B_1650 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)))
-- Once.CCC.Codegen.AllocExpandChain.Step._._._._.by
d_by_2196 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_by_2196 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22 ~v23 v24
  = du_by_2196 v10 v21 v22 v24
du_by_2196 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_by_2196 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe
                    seq (coe v5) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
             else coe
                    seq (coe v5)
                    (coe
                       du_fro'8242'_1792
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.d_l'45'live_446
                          (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'loc_366
                             (coe v0))
                          v1 v2 erased))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.nfree
d_nfree_2208 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_nfree_2208 = erased
-- Once.CCC.Codegen.AllocExpandChain.Step._._._.lsize
d_lsize_2246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lsize_2246 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12 v13
             ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21 v22 v23 v24 v25 ~v26
  = du_lsize_2246 v0 v8 v10 v11 v12 v13 v21 v22 v23 v24 v25
du_lsize_2246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lsize_2246 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v8 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v11
        -> case coe v11 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
               -> coe
                    MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'csize_436 v2
                    (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                       (coe
                          du_inmap_1870 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
                          (coe v13)))
                    (coe
                       du_inB'45'live_1666 (coe v1)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_inmap_1870 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
                             (coe v13))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v11
        -> coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lsize_444 v2 v6
             v7 v11 v9 v10 erased
      _ -> MAlonzo.RTE.mazUnreachableError
