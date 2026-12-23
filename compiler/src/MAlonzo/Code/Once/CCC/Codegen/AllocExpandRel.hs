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

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandPc
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress

-- Once.CCC.Codegen.AllocExpandRel._.FlatState
d_FlatState_12 a0 = ()
-- Once.CCC.Codegen.AllocExpandRel._.FlatState.falloc
d_falloc_18 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_falloc_18 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Codegen.AllocExpandRel._.FlatState.fclosure
d_fclosure_20 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_20 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Codegen.AllocExpandRel._.FlatState.flink
d_flink_22 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_22 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Codegen.AllocExpandRel._.FlatState.floc
d_floc_24 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_floc_24 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Codegen.AllocExpandRel._.FlatState.fpc
d_fpc_26 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_26 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Codegen.AllocExpandRel._.FlatState.fret
d_fret_28 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_28 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Codegen.AllocExpandRel._.off
d_off_32 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer
d_off_32 ~v0 = du_off_32
du_off_32 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer
du_off_32
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandPc.du_off_44
-- Once.CCC.Codegen.AllocExpandRel._.rec-loc
d_rec'45'loc_38 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
d_rec'45'loc_38 ~v0 = du_rec'45'loc_38
du_rec'45'loc_38 ::
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
du_rec'45'loc_38
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
-- Once.CCC.Codegen.AllocExpandRel._.rv
d_rv_40 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rv_40 ~v0 = du_rv_40
du_rv_40 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rv_40
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rv_32
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel
d_LRel_46 a0 a1 a2 a3 a4 a5 = ()
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-fault
d_l'45'fault_116 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'fault_116 = erased
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-halt
d_l'45'halt_118 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'halt_118 = erased
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-heap
d_l'45'heap_120 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'heap_120 = erased
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-left
d_l'45'left_122 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'left_122 = erased
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-live
d_l'45'live_124 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_l'45'live_124 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.d_l'45'live_446
      (coe v0)
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-log
d_l'45'log_126 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'log_126 = erased
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-ok
d_l'45'ok_128 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'ok_128 = erased
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-regs
d_l'45'regs_130 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'regs_130 = erased
-- Once.CCC.Codegen.AllocExpandRel._.L.LRel.l-stack
d_l'45'stack_132 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'stack_132 = erased
-- Once.CCC.Codegen.AllocExpandRel.Live
d_Live_142 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer -> ()
d_Live_142 = erased
-- Once.CCC.Codegen.AllocExpandRel.Chain
d_Chain_148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_Chain_148 = erased
-- Once.CCC.Codegen.AllocExpandRel.chain-frame
d_chain'45'frame_174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  AgdaAny -> AgdaAny
d_chain'45'frame_174 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6
  = du_chain'45'frame_174 v3 v6
du_chain'45'frame_174 :: [Integer] -> AgdaAny -> AgdaAny
du_chain'45'frame_174 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> case coe v7 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                        (coe du_chain'45'frame_174 (coe v3) (coe v9))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel
d_Rel_224 a0 a1 a2 a3 a4 a5 = ()
data T_Rel_224
  = C_constructor_450 (Integer -> Integer) (Integer -> [Integer])
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394
                      (Integer ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                      (Integer ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                      (Integer ->
                       Integer ->
                       MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       Integer ->
                       MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20)
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      (Integer ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       Integer ->
                       MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
                       Integer ->
                       AgdaAny ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
-- Once.CCC.Codegen.AllocExpandRel._.Rel.ρ
d_ρ_340 :: T_Rel_224 -> Integer -> Integer
d_ρ_340 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.lists
d_lists_342 :: T_Rel_224 -> Integer -> [Integer]
d_lists_342 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-pc
d_r'45'pc_344 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'pc_344 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-ret
d_r'45'ret_346 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'ret_346 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-link
d_r'45'link_348 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'link_348 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-frame
d_r'45'frame_350 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'frame_350 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-saved
d_r'45'saved_352 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'saved_352 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-slots
d_r'45'slots_354 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'slots_354 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-next-slot
d_r'45'next'45'slot_356 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'next'45'slot_356 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-marks
d_r'45'marks_358 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'marks_358 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-inj
d_r'45'inj_364 ::
  T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'inj_364 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-loc
d_r'45'loc_366 ::
  T_Rel_224 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394
d_r'45'loc_366 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-clo
d_r'45'clo_368 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'clo_368 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-size
d_r'45'size_372 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'size_372 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-below
d_r'45'below_376 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r'45'below_376 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-not-free
d_r'45'not'45'free_384 ::
  T_Rel_224 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_r'45'not'45'free_384 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-heads
d_r'45'heads_390 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r'45'heads_390 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v17
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-lpos
d_r'45'lpos_396 ::
  T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lpos_396 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-lbelow
d_r'45'lbelow_402 ::
  T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lbelow_402 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v19
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-luniq
d_r'45'luniq_406 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_r'45'luniq_406 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v20
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-lone
d_r'45'lone_414 ::
  T_Rel_224 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'lone_414 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-next
d_r'45'next_416 ::
  T_Rel_224 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'next_416 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v22
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-pnext
d_r'45'pnext_418 ::
  T_Rel_224 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'pnext_418 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v23
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-pfresh
d_r'45'pfresh_422 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'pfresh_422 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-ρbelow
d_r'45'ρbelow_426 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'ρbelow_426 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v25
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-nofree
d_r'45'nofree_430 ::
  T_Rel_224 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'nofree_430 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-rec0
d_r'45'rec0_432 ::
  T_Rel_224 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'rec0_432 = erased
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-csize
d_r'45'csize_436 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'csize_436 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v28
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-lsize
d_r'45'lsize_444 ::
  T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lsize_444 v0
  = case coe v0 of
      C_constructor_450 v1 v2 v12 v14 v15 v17 v18 v19 v20 v22 v23 v25 v28 v29
        -> coe v29
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRel._.Rel.r-unsized
d_r'45'unsized_448 ::
  T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'unsized_448 = erased
