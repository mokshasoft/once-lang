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

module MAlonzo.Code.Once.CCC.Codegen.ImageSymbols where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Once.Target.SymbolFresh

-- Once.CCC.Codegen.ImageSymbols.entry-symbol
d_entry'45'symbol_8 :: MAlonzo.Code.Agda.Builtin.String.T_String_6
d_entry'45'symbol_8 = coe ("once_main" :: Data.Text.Text)
-- Once.CCC.Codegen.ImageSymbols.ctrl-defs
d_ctrl'45'defs_10 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_2912 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_ctrl'45'defs_10 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2914 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2916 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2918 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_2920 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2922 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_callee_34 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2924 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2926 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2928 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2930
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.ctrl-refs
d_ctrl'45'refs_16 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_2912 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_ctrl'45'refs_16 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2914 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2916 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2918 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_2920 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2922 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2924 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2926 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Label.d_labelSym_198
                (coe
                   MAlonzo.Code.Once.CCC.Label.C_callee_34
                   (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2928 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2930
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'leave'45'symbol_164)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.instr-defs
d_instr'45'defs_26 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_instr'45'defs_26 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014 v2
           -> coe d_ctrl'45'defs_10 (coe v2)
         _ -> coe v1)
-- Once.CCC.Codegen.ImageSymbols.part-refs
d_part'45'refs_30 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_part'45'refs_30 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Codegen.ImageSymbols.stack-refs
d_stack'45'refs_32 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_stack'45'refs_32 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Codegen.ImageSymbols.place-refs
d_place'45'refs_34 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_2966 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_place'45'refs_34 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_2972 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.src-refs
d_src'45'refs_36 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_2974 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_src'45'refs_36 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978 v1
        -> coe d_place'45'refs_34 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2982 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_2984 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_2990 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_2992 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Once.CCC.Label.d_thunkSym_188 (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.instr-refs
d_instr'45'refs_42 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_instr'45'refs_42 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996 v2 v3
           -> coe d_src'45'refs_36 (coe v2)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998 v2 v3
           -> coe d_place'45'refs_34 (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3006 v2 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_58
                   (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v4)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3014 v2
           -> coe d_ctrl'45'refs_16 (coe v2)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3018 v2
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   d_stack'45'refs_32
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_2962 (coe v2)))
                (coe
                   d_part'45'refs_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_2960 (coe v2)))
         _ -> coe v1)
-- Once.CCC.Codegen.ImageSymbols.adefs
d_adefs_54 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_adefs_54 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_instr'45'defs_26 (coe v1)) (coe d_adefs_54 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.ImageSymbols.arefs
d_arefs_60 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_arefs_60 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_instr'45'refs_42 (coe v1)) (coe d_arefs_60 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
