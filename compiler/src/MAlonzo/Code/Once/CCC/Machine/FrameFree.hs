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

module MAlonzo.Code.Once.CCC.Machine.FrameFree where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Machine.FrameFree.PlaceW
d_PlaceW_8 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3730 -> ()
d_PlaceW_8 = erased
-- Once.CCC.Machine.FrameFree.SrcW
d_SrcW_12 :: MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3738 -> ()
d_SrcW_12 = erased
-- Once.CCC.Machine.FrameFree.FrameFreeI
d_FrameFreeI_16 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_FrameFreeI_16 = erased
-- Once.CCC.Machine.FrameFree.EmittableI
d_EmittableI_22 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_EmittableI_22 = erased
-- Once.CCC.Machine.FrameFree.ImageI
d_ImageI_28 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_ImageI_28 = erased
-- Once.CCC.Machine.FrameFree.emittable-image
d_emittable'45'image_34 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  AgdaAny -> AgdaAny
d_emittable'45'image_34 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v2 v3
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v2 v3
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v2 v3 v4
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v2 v3
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v2
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v2
        -> coe seq (coe v2) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v2
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3782 v2
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v2 v3 v4
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v2
        -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.FrameFree.CoveredI
d_CoveredI_86 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_CoveredI_86 = erased
-- Once.CCC.Machine.FrameFree.RoomL
d_RoomL_90 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 -> ()
d_RoomL_90 = erased
-- Once.CCC.Machine.FrameFree.frame-free-emittable
d_frame'45'free'45'emittable_94 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  AgdaAny -> AgdaAny
d_frame'45'free'45'emittable_94 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v2 v3
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v2 v3
        -> coe v1
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v2
        -> coe seq (coe v2) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.FrameFree.FrameFreeT
d_FrameFreeT_102 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] -> ()
d_FrameFreeT_102 = erased
-- Once.CCC.Machine.FrameFree.frame-free-++
d_frame'45'free'45''43''43'_112 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  AgdaAny -> AgdaAny -> AgdaAny
d_frame'45'free'45''43''43'_112 v0 ~v1 v2 v3
  = du_frame'45'free'45''43''43'_112 v0 v2 v3
du_frame'45'free'45''43''43'_112 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  AgdaAny -> AgdaAny -> AgdaAny
du_frame'45'free'45''43''43'_112 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                    (coe du_frame'45'free'45''43''43'_112 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.FrameFree.frame-free-all
d_frame'45'free'45'all_134 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_frame'45'free'45'all_134 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v4
                    (d_frame'45'free'45'all_134 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.FrameFree.frame-free-nest
d_frame'45'free'45'nest_148 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
d_frame'45'free'45'nest_148 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v4 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                    (coe d_frame'45'free'45'nest_148 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.FrameFree._._.KeepsMarks
d_KeepsMarks_162 a0 a1 = ()
-- Once.CCC.Machine.FrameFree._._.exec-abstract
d_exec'45'abstract_228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_228 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7076
      (coe v0)
-- Once.CCC.Machine.FrameFree._._.exec-load-from-slot-with-value
d_exec'45'load'45'from'45'slot'45'with'45'value_234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'load'45'from'45'slot'45'with'45'value_234 ~v0
  = du_exec'45'load'45'from'45'slot'45'with'45'value_234
du_exec'45'load'45'from'45'slot'45'with'45'value_234 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'load'45'from'45'slot'45'with'45'value_234
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'from'45'slot'45'with'45'value_4236
-- Once.CCC.Machine.FrameFree._._.exec-restore-input-with-value
d_exec'45'restore'45'input'45'with'45'value_240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'restore'45'input'45'with'45'value_240 ~v0
  = du_exec'45'restore'45'input'45'with'45'value_240
du_exec'45'restore'45'input'45'with'45'value_240 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'restore'45'input'45'with'45'value_240
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'restore'45'input'45'with'45'value_4244
-- Once.CCC.Machine.FrameFree._._.exec-trace
d_exec'45'trace_254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace_254 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'trace_7078 (coe v0)
-- Once.CCC.Machine.FrameFree._._.load-src
d_load'45'src_302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3738 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_load'45'src_302 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6932 (coe v0)
-- Once.CCC.Machine.FrameFree._._.store-place
d_store'45'place_392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3730 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_store'45'place_392 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_7012 (coe v0)
-- Once.CCC.Machine.FrameFree._._.KeepsMarks.km-fr
d_km'45'fr_414 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_KeepsMarks_6020 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'fr_414 = erased
-- Once.CCC.Machine.FrameFree._._.KeepsMarks.km-size
d_km'45'size_416 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_KeepsMarks_6020 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'size_416 = erased
-- Once.CCC.Machine.FrameFree._._.KeepsMarks.km-upd
d_km'45'upd_418 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_KeepsMarks_6020 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'upd_418 = erased
-- Once.CCC.Machine.FrameFree._.load-from-slot-alloc
d_load'45'from'45'slot'45'alloc_432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'from'45'slot'45'alloc_432 = erased
-- Once.CCC.Machine.FrameFree._.restore-input-alloc
d_restore'45'input'45'alloc_448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_restore'45'input'45'alloc_448 = erased
-- Once.CCC.Machine.FrameFree._.exec-abstract-preserves-next-slot
d_exec'45'abstract'45'preserves'45'next'45'slot_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'abstract'45'preserves'45'next'45'slot_464 = erased
-- Once.CCC.Machine.FrameFree._.exec-trace-preserves-next-slot
d_exec'45'trace'45'preserves'45'next'45'slot_534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'preserves'45'next'45'slot_534 = erased
-- Once.CCC.Machine.FrameFree._.load-from-slot-state
d_load'45'from'45'slot'45'state_588 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'from'45'slot'45'state_588 = erased
-- Once.CCC.Machine.FrameFree._.restore-input-state
d_restore'45'input'45'state_610 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_restore'45'input'45'state_610 = erased
-- Once.CCC.Machine.FrameFree._.load-from-slot-alloc-full
d_load'45'from'45'slot'45'alloc'45'full_632 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'from'45'slot'45'alloc'45'full_632 = erased
-- Once.CCC.Machine.FrameFree._.restore-input-alloc-full
d_restore'45'input'45'alloc'45'full_654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_restore'45'input'45'alloc'45'full_654 = erased
-- Once.CCC.Machine.FrameFree._.gate-nsi
d_gate'45'nsi_676 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gate'45'nsi_676 = erased
-- Once.CCC.Machine.FrameFree._.load-src-nsi
d_load'45'src'45'nsi_712 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3738 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'src'45'nsi_712 = erased
-- Once.CCC.Machine.FrameFree._.store-place-nsi
d_store'45'place'45'nsi_802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3730 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'place'45'nsi_802 = erased
-- Once.CCC.Machine.FrameFree._.ns-keeps
d_ns'45'keeps_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_KeepsMarks_6020
d_ns'45'keeps_838 = erased
-- Once.CCC.Machine.FrameFree._.exec-abstract-state-nsi
d_exec'45'abstract'45'state'45'nsi_858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'abstract'45'state'45'nsi_858 = erased
-- Once.CCC.Machine.FrameFree._.exec-abstract-alloc-nsi
d_exec'45'abstract'45'alloc'45'nsi_956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'abstract'45'alloc'45'nsi_956 = erased
-- Once.CCC.Machine.FrameFree._.exec-trace-nsi
d_exec'45'trace'45'nsi_1046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace'45'nsi_1046 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
      (:) v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> let v10
                        = MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124 (coe v2) in
                  coe
                    (if coe v10
                       then coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
                       else coe
                              d_exec'45'trace'45'nsi_1046 (coe v0) (coe v7)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7076
                                    (coe v0) (coe v6) (coe v2)
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkAllocState_1636
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1620
                                          (coe v3))
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1622
                                          (coe v3))
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1624
                                          (coe v3))
                                       (coe v4)
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1628
                                          (coe v3))
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1630
                                          (coe v3))
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1632
                                          (coe v3))
                                       (coe
                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_marks_1634
                                          (coe v3)))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7076
                                    (coe v0) (coe v6) (coe v2) (coe v3)))
                              (coe v4) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
