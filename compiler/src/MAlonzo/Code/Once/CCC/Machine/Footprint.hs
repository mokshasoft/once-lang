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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3666
d_ctrl'45'of_16 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3782 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.heap-of
d_heap'45'of_20 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe T_HeapOp_8
d_heap'45'of_20 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'alloc_10 (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'free_12 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3782 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'chain_14 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.room-of
d_room'45'of_32 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_3718
d_room'45'of_32 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3782 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.FpView
d_FpView_36 a0 = ()
data T_FpView_36
  = C_fv'45'ctrl_40 | C_fv'45'alloc_46 | C_fv'45'free_50 |
    C_fv'45'room_54 | C_fv'45'chain_62 | C_fv'45'other_66
-- Once.CCC.Machine.Footprint.fpView
d_fpView_70 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_FpView_36
d_fpView_70 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v1 v2
        -> coe C_fv'45'other_66
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v1 v2
        -> coe C_fv'45'other_66
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe C_fv'45'other_66
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v1 v2 v3
        -> coe C_fv'45'other_66
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe C_fv'45'other_66
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v1 v2
        -> coe C_fv'45'alloc_46
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v1
        -> coe C_fv'45'other_66
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v1
        -> coe C_fv'45'ctrl_40
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v1
        -> coe C_fv'45'free_50
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3782 v1
        -> coe C_fv'45'room_54
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v1 v2 v3
        -> coe C_fv'45'chain_62
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v1
        -> coe C_fv'45'other_66
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.just≢nothing
d_just'8802'nothing_92 ::
  () ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_just'8802'nothing_92 = erased
-- Once.CCC.Machine.Footprint.no-alloc-of
d_no'45'alloc'45'of_100 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'alloc'45'of_100 = erased
-- Once.CCC.Machine.Footprint.no-free-of
d_no'45'free'45'of_112 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'free'45'of_112 = erased
-- Once.CCC.Machine.Footprint.HeapOpView
d_HeapOpView_118 a0 = ()
data T_HeapOpView_118
  = C_ho'45'alloc_124 | C_ho'45'free_128 | C_ho'45'chain_136 |
    C_ho'45'none_140
-- Once.CCC.Machine.Footprint.heapOpView
d_heapOpView_144 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_HeapOpView_118
d_heapOpView_144 v0 = coe du_go_154 (coe d_fpView_70 (coe v0))
-- Once.CCC.Machine.Footprint._.go
d_go_154 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_FpView_36 -> T_HeapOpView_118
d_go_154 ~v0 ~v1 v2 = du_go_154 v2
du_go_154 :: T_FpView_36 -> T_HeapOpView_118
du_go_154 v0
  = case coe v0 of
      C_fv'45'ctrl_40 -> coe C_ho'45'none_140
      C_fv'45'alloc_46 -> coe C_ho'45'alloc_124
      C_fv'45'free_50 -> coe C_ho'45'free_128
      C_fv'45'room_54 -> coe C_ho'45'none_140
      C_fv'45'chain_62 -> coe C_ho'45'chain_136
      C_fv'45'other_66 -> coe C_ho'45'none_140
      _ -> MAlonzo.RTE.mazUnreachableError
