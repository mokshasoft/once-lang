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

module MAlonzo.Code.Once.CCC.Machine.Footprint where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Machine.Footprint.HeapOp
d_HeapOp_8 = ()
data T_HeapOp_8
  = C_h'45'alloc_10 Integer | C_h'45'free_12 Integer |
    C_h'45'chain_14 Integer
-- Once.CCC.Machine.Footprint.ctrl-of
d_ctrl'45'of_16 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3332
d_ctrl'45'of_16 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3416 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3418 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3420
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3426 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3428
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3430 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3432 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3434 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3436 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3438 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3440 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.heap-of
d_heap'45'of_20 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  Maybe T_HeapOp_8
d_heap'45'of_20 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3416 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3418 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3420
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3426 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3428
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3430 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'alloc_10 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3432 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3434 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3436 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'free_12 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3438 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3440 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'chain_14 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.room-of
d_room'45'of_28 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3374
d_room'45'of_28 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3416 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3418 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3420
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3426 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3428
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3430 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3432 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3434 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3436 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3438 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3440 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.FpView
d_FpView_32 a0 = ()
data T_FpView_32
  = C_fv'45'ctrl_36 | C_fv'45'alloc_40 | C_fv'45'free_44 |
    C_fv'45'room_48 | C_fv'45'chain_52 | C_fv'45'other_56
-- Once.CCC.Machine.Footprint.fpView
d_fpView_60 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  T_FpView_32
d_fpView_60 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3416 v1 v2
        -> coe C_fv'45'other_56
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3418 v1 v2
        -> coe C_fv'45'other_56
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3420
        -> coe C_fv'45'other_56
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3426 v1 v2 v3
        -> coe C_fv'45'other_56
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3428
        -> coe C_fv'45'other_56
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3430 v1
        -> coe C_fv'45'alloc_40
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3432 v1
        -> coe C_fv'45'other_56
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3434 v1
        -> coe C_fv'45'ctrl_36
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3436 v1
        -> coe C_fv'45'free_44
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3438 v1
        -> coe C_fv'45'room_48
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3440 v1
        -> coe C_fv'45'chain_52
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.just≢nothing
d_just'8802'nothing_76 ::
  () ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_just'8802'nothing_76 = erased
-- Once.CCC.Machine.Footprint.no-alloc-of
d_no'45'alloc'45'of_82 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'alloc'45'of_82 = erased
-- Once.CCC.Machine.Footprint.no-free-of
d_no'45'free'45'of_92 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'free'45'of_92 = erased
-- Once.CCC.Machine.Footprint.HeapOpView
d_HeapOpView_98 a0 = ()
data T_HeapOpView_98
  = C_ho'45'alloc_102 | C_ho'45'free_106 | C_ho'45'chain_110 |
    C_ho'45'none_114
-- Once.CCC.Machine.Footprint.heapOpView
d_heapOpView_118 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  T_HeapOpView_98
d_heapOpView_118 v0 = coe du_go_128 (coe d_fpView_60 (coe v0))
-- Once.CCC.Machine.Footprint._.go
d_go_128 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414 ->
  T_FpView_32 -> T_HeapOpView_98
d_go_128 ~v0 ~v1 v2 = du_go_128 v2
du_go_128 :: T_FpView_32 -> T_HeapOpView_98
du_go_128 v0
  = case coe v0 of
      C_fv'45'ctrl_36 -> coe C_ho'45'none_114
      C_fv'45'alloc_40 -> coe C_ho'45'alloc_102
      C_fv'45'free_44 -> coe C_ho'45'free_106
      C_fv'45'room_48 -> coe C_ho'45'none_114
      C_fv'45'chain_52 -> coe C_ho'45'chain_110
      C_fv'45'other_56 -> coe C_ho'45'none_114
      _ -> MAlonzo.RTE.mazUnreachableError
