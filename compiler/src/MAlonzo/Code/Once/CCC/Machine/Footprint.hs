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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3596
d_ctrl'45'of_16 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3690 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3692 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3694
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3700 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3702
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3704 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3706 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3708 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3710 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3712 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3714 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3716 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.heap-of
d_heap'45'of_20 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  Maybe T_HeapOp_8
d_heap'45'of_20 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3690 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3692 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3694
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3700 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3702
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3704 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'alloc_10 (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3706 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3708 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3710 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'free_12 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3712 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3714 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'chain_14 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3716 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.room-of
d_room'45'of_28 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3648
d_room'45'of_28 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3690 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3692 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3694
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3700 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3702
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3704 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3706 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3708 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3710 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3712 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3714 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3716 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.FpView
d_FpView_32 a0 = ()
data T_FpView_32
  = C_fv'45'ctrl_36 | C_fv'45'alloc_42 | C_fv'45'free_46 |
    C_fv'45'room_50 | C_fv'45'chain_54 | C_fv'45'other_58
-- Once.CCC.Machine.Footprint.fpView
d_fpView_62 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  T_FpView_32
d_fpView_62 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3690 v1 v2
        -> coe C_fv'45'other_58
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3692 v1 v2
        -> coe C_fv'45'other_58
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3694
        -> coe C_fv'45'other_58
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3700 v1 v2 v3
        -> coe C_fv'45'other_58
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3702
        -> coe C_fv'45'other_58
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3704 v1 v2
        -> coe C_fv'45'alloc_42
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3706 v1
        -> coe C_fv'45'other_58
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3708 v1
        -> coe C_fv'45'ctrl_36
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3710 v1
        -> coe C_fv'45'free_46
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3712 v1
        -> coe C_fv'45'room_50
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3714 v1
        -> coe C_fv'45'chain_54
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3716 v1
        -> coe C_fv'45'other_58
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.just≢nothing
d_just'8802'nothing_80 ::
  () ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_just'8802'nothing_80 = erased
-- Once.CCC.Machine.Footprint.no-alloc-of
d_no'45'alloc'45'of_88 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'alloc'45'of_88 = erased
-- Once.CCC.Machine.Footprint.no-free-of
d_no'45'free'45'of_100 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'free'45'of_100 = erased
-- Once.CCC.Machine.Footprint.HeapOpView
d_HeapOpView_106 a0 = ()
data T_HeapOpView_106
  = C_ho'45'alloc_112 | C_ho'45'free_116 | C_ho'45'chain_120 |
    C_ho'45'none_124
-- Once.CCC.Machine.Footprint.heapOpView
d_heapOpView_128 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  T_HeapOpView_106
d_heapOpView_128 v0 = coe du_go_138 (coe d_fpView_62 (coe v0))
-- Once.CCC.Machine.Footprint._.go
d_go_138 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  T_FpView_32 -> T_HeapOpView_106
d_go_138 ~v0 ~v1 v2 = du_go_138 v2
du_go_138 :: T_FpView_32 -> T_HeapOpView_106
du_go_138 v0
  = case coe v0 of
      C_fv'45'ctrl_36 -> coe C_ho'45'none_124
      C_fv'45'alloc_42 -> coe C_ho'45'alloc_112
      C_fv'45'free_46 -> coe C_ho'45'free_116
      C_fv'45'room_50 -> coe C_ho'45'none_124
      C_fv'45'chain_54 -> coe C_ho'45'chain_120
      C_fv'45'other_58 -> coe C_ho'45'none_124
      _ -> MAlonzo.RTE.mazUnreachableError
