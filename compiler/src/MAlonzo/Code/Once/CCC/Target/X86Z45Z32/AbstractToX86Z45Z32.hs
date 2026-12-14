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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z32.AbstractToX86Z45Z32 where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.CCC.Codegen.SigOpCall
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax
import qualified MAlonzo.Code.Once.Float.Word
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Float.Dyadic
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Once.Target.SymbolFresh
import qualified MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg
import qualified MAlonzo.Code.Once.Type

-- Once.CCC.Target.X86-32.AbstractToX86-32.IntW.fromℤ
d_fromℤ_12 :: Integer -> Integer
d_fromℤ_12
  = coe MAlonzo.Code.Once.Spec.Word.d_fromℤ_22 (coe (32 :: Integer))
-- Once.CCC.Target.X86-32.AbstractToX86-32.IntW.modulus
d_modulus_14 :: Integer
d_modulus_14
  = coe
      MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer))
-- Once.CCC.Target.X86-32.AbstractToX86-32.slot-to-disp
d_slot'45'to'45'disp_16 :: Integer -> Integer
d_slot'45'to'45'disp_16 v0
  = coe
      mulInt (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slot'45'size_104)
-- Once.CCC.Target.X86-32.AbstractToX86-32.room-code
d_room'45'code_20 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_room'45'code_20 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
               (coe (1 :: Integer))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe
                     MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                     (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                     (addInt
                        (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                           (coe v0))))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_88)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78
                     (coe
                        MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_90)
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                              (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                              (coe (1 :: Integer))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.fits-or-out
d_fits'45'or'45'out_24 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_fits'45'or'45'out_24 v0 v1
  = if coe v0
      then coe v1
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Target.X86-32.AbstractToX86-32.room-fits?
d_room'45'fits'63'_28 :: Integer -> Bool
d_room'45'fits'63'_28 v0
  = coe
      ltInt
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106 (coe v0))
      (coe
         MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
-- Once.CCC.Target.X86-32.AbstractToX86-32.out-code
d_out'45'code_32 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_out'45'code_32
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Target.X86-32.AbstractToX86-32.part
d_part_34 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_part_34 v0 v1 = if coe v0 then coe v1 else coe d_out'45'code_32
-- Once.CCC.Target.X86-32.AbstractToX86-32.heap-room
d_heap'45'room_38 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_heap'45'room_38 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                  (coe
                     MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                  (coe (0 :: Integer)))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe (1 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                     (coe
                        MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                        (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                        (addInt
                           (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                              (coe v0))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_88)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_90)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.stack-room
d_stack'45'room_42 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_stack'45'room_42 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe (1 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                     (coe
                        MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                        (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                        (addInt
                           (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                              (coe v0))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd_88)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'1_90)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.heap-code
d_heap'45'code_46 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_heap'45'code_46 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             d_part_34 (coe d_room'45'fits'63'_28 (coe v0))
             (coe d_heap'45'room_38 (coe v0))
-- Once.CCC.Target.X86-32.AbstractToX86-32.stack-code
d_stack'45'code_50 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_stack'45'code_50 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             d_part_34 (coe d_room'45'fits'63'_28 (coe v0))
             (coe d_stack'45'room_42 (coe v0))
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-room-c
d_lower'45'room'45'c_54 ::
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'room'45'c_54 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe (1 :: Integer))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                     (coe
                        MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                        (MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (32 :: Integer)))
                        (addInt
                           (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                              (coe v2))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jbe'45'fwd2_92)
                  (coe
                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                     (coe
                        d_fits'45'or'45'out_24 (coe v0)
                        (coe d_room'45'code_20 (coe addInt (coe v1) (coe v2))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                              (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                              (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                 (coe
                                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                                    (coe v2))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                                 (coe
                                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                                    (coe
                                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                                       (coe
                                          MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                                       (coe (0 :: Integer))))
                                 (coe
                                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                    (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_local'45'2_94)
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-room
d_lower'45'room_62 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'room_62 v0 v1
  = coe
      d_lower'45'room'45'c_54
      (coe d_room'45'fits'63'_28 (coe addInt (coe v0) (coe v1))) (coe v0)
      (coe v1)
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-out
d_lower'45'out_68 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'out_68
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                     (coe
                        MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                     (coe (0 :: Integer))))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-pick
d_lower'45'pick_70 ::
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'pick_70 v0 v1 v2
  = if coe v0
      then coe d_lower'45'room_62 (coe v1) (coe v2)
      else coe d_lower'45'out_68
-- Once.CCC.Target.X86-32.AbstractToX86-32.lower-code
d_lower'45'code_80 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_lower'45'code_80 v0 v1
  = coe
      d_lower'45'pick_70 (coe d_room'45'fits'63'_28 (coe v1)) (coe v0)
      (coe v1)
-- Once.CCC.Target.X86-32.AbstractToX86-32.room-code′
d_room'45'code'8242'_86 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_room'45'code'8242'_86 v0 v1
  = case coe v1 of
      0 -> coe d_heap'45'code_46 (coe v0)
      _ -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_lower'45'code_80 (coe v0) (coe v1))
             (coe d_heap'45'code_46 (coe v0))
-- Once.CCC.Target.X86-32.AbstractToX86-32.start-tail
d_start'45'tail_94 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_start'45'tail_94 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
               (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                     (coe v1))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                        (coe (0 :: Integer))))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                     (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Target.X86-32.AbstractToX86-32.reg-for
d_reg'45'for_100 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
d_reg'45'for_100 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v1
        -> coe
             MAlonzo.Code.Once.Target.GpOrder.du_at_90
             MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.d_gp'45'order_34 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.ext-move
d_ext'45'move_104 ::
  Bool -> [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_ext'45'move_104 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      else coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
-- Once.CCC.Target.X86-32.AbstractToX86-32.SigOpLower.sigop-code
d_sigop'45'code_108 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_sigop'45'code_108 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78)
      (coe d_ext'45'move_104) v3 v4 v5
-- Once.CCC.Target.X86-32.AbstractToX86-32.SigOpLower.sigop-code-ext
d_sigop'45'code'45'ext_110 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_110 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.SigOpLower.sigop-code-int
d_sigop'45'code'45'int_112 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_112 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.sigop-code
d_sigop'45'code_120 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_sigop'45'code_120 ~v0 ~v1 ~v2 = du_sigop'45'code_120
du_sigop'45'code_120 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
du_sigop'45'code_120
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78)
      (coe d_ext'45'move_104)
-- Once.CCC.Target.X86-32.AbstractToX86-32.sigop-code-int
d_sigop'45'code'45'int_132 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_132 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.sigop-code-ext
d_sigop'45'code'45'ext_144 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_144 = erased
-- Once.CCC.Target.X86-32.AbstractToX86-32.place-of
d_place'45'of_146 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3502 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34
d_place'45'of_146 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3504 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)
                (coe d_slot'45'to'45'disp_16 (coe v1)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3506 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                (coe d_reg'45'for_100 (coe v1))
                (coe d_slot'45'to'45'disp_16 (coe v2)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3508 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_abs'45'sym_18
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                (coe d_slot'45'to'45'disp_16 (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.ropnd-of
d_ropnd'45'of_156 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_772 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34
d_ropnd'45'of_156 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_774 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
             (coe d_reg'45'for_100 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_776 v1 v2
        -> coe
             d_place'45'of_146
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3506 (coe v1)
                (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_778 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.ccOf
d_ccOf_166 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Bool -> MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Cc_20
d_ccOf_166 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'lt_8
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ge_28
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'l_26
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'le_10
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'g_30
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'le_32
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'gt_12
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'le_32
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'g_30
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ge_14
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'l_26
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ge_28
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ne_24
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'e_22
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ne_18
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'e_22
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ne_24
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-abstract
d_compile'45'abstract_168 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_compile'45'abstract_168 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3532 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3512 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_100 (coe v2)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_100 (coe v3))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3514 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_100 (coe v2)))
                       (coe d_place'45'of_146 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3516 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_lea_46
                       (coe d_reg'45'for_100 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)
                          (coe d_slot'45'to'45'disp_16 (coe v3))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3518 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_lea_46
                       (coe d_reg'45'for_100 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                          (coe d_reg'45'for_100 (coe v3))
                          (coe d_slot'45'to'45'disp_16 (coe v4))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3520 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe d_reg'45'for_100 (coe v2)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3526 v3 v4 v5
               -> case coe v4 of
                    MAlonzo.Code.Once.Type.C_fits'45'int_26
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe d_reg'45'for_100 (coe v2)))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                 (coe
                                    MAlonzo.Code.Once.Spec.Word.d_fromℤ_22 (coe (32 :: Integer))
                                    (coe v5))))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.Type.C_fits'45'float_28
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe d_reg'45'for_100 (coe v2)))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                 (coe
                                    MAlonzo.Code.Once.Float.Word.d_round_58
                                    (coe MAlonzo.Code.Once.Spec.Float.Dyadic.d_binary32_50)
                                    (coe v5))))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3528 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov'45'code_98
                       (coe d_reg'45'for_100 (coe v2)) (coe v3))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3534 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe d_place'45'of_146 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe d_reg'45'for_100 (coe v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3536
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call_76
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
                      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ebx_12)
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slot'45'size_104))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3542 v1 v2 v3
        -> coe
             du_sigop'45'code_120
             (coe
                MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
                (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_block'45'answer_10
                (coe MAlonzo.Code.Once.SigOp.Info.d_conB_122 (coe v3)))
             (MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_74
                (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3544
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ebx_12))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3546 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe d_reg'45'for_100 (coe v1)))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                   (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18))
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                         (coe v2))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3548 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_788
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                          (coe (1 :: Integer))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sbb_56
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                                (coe (1 :: Integer))))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_790
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                          (coe (1 :: Integer))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sbb_56
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imul_58
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_796 v2 v3 v4 v5 v6
               -> coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop.du_rsigop'45'x86'45'32_76
                    (coe v4)
                    (coe
                       MAlonzo.Code.Data.List.Base.du_map_22 (coe d_ropnd'45'of_156)
                       (coe v5))
                    (coe d_reg'45'for_100 (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3550 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3450 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_label_96
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3452 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jmp'45'l_100
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3454 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base_12
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                          (coe (0 :: Integer))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_je_74
                          (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3456 v2 v3 v4
               -> case coe v2 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_782 v5
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_test_66
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_100 (coe v5)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_100 (coe v5))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_je_74
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_test_66
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_100 (coe v5)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                        (coe d_reg'45'for_100 (coe v5))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jne_70
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_784 v5 v6 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_64
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                                 (coe d_reg'45'for_100 (coe v6)))
                              (coe d_ropnd'45'of_156 (coe v7)))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_jcc_72
                                 (coe d_ccOf_166 (coe v5) (coe v3))
                                 (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3458 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_label_96
                       (coe MAlonzo.Code.Once.CCC.Label.C_callee_34 (coe v2)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                             (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                                (coe v3))))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3460 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36
                          (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.d_slots_106
                             (coe v2))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_ret_82)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3462 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'l_80
                       (coe
                          MAlonzo.Code.Once.CCC.Label.C_callee_34
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3464 v2 v3
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_fits'45'or'45'out_24
                       (coe d_room'45'fits'63'_28 (coe addInt (coe v2) (coe v3)))
                       (coe d_room'45'code_20 (coe addInt (coe v2) (coe v3))))
                    (coe d_start'45'tail_94 (coe v2) (coe v3))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3466
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_call'45'sym_78
                       (coe
                          MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'leave'45'symbol_164))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3552 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3554 v1
        -> coe
             d_room'45'code'8242'_86
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3496 (coe v1))
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3498 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3556 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-trace-cnt
d_compile'45'trace'45'cnt_262 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_compile'45'trace'45'cnt_262 ~v0 v1 v2
  = du_compile'45'trace'45'cnt_262 v1 v2
du_compile'45'trace'45'cnt_262 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_compile'45'trace'45'cnt_262 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_compile'45'trace'45'cnt_262 (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_compile'45'abstract_168 (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_compile'45'trace'45'cnt_262 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-trace
d_compile'45'trace_280 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_compile'45'trace_280 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_compile'45'abstract_168 (coe v1))
             (coe d_compile'45'trace_280 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.AbstractToX86-32.compile-trace-cnt-agrees
d_compile'45'trace'45'cnt'45'agrees_292 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3530] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compile'45'trace'45'cnt'45'agrees_292 = erased
